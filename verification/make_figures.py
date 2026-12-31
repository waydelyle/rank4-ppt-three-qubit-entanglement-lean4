#!/usr/bin/env python3
"""
Hardened publication PNG figure generator for Rank-4 Three-Qubit PPT States.

Rebuilds both publication PNG figures from data/extension_curve.csv (or a
verified external CSV via --data), producing crisp high-DPI PNGs (<= 250 KB each)
with zero em/en dashes, full mathematical verification of input data before
rendering, full PNG structural + Pillow validation, pre-preflight dir_fd binding,
.git/.GIT blocking, immutable canonical figure protection, and atomic publication.
"""

from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import atexit
import io
import math
import os
import tempfile
from pathlib import Path
from typing import Any

for _env_key in (
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "MKL_NUM_THREADS",
    "RAYON_NUM_THREADS",
    "NUMEXPR_NUM_THREADS",
):
    os.environ[_env_key] = "1"

SCRIPT_DIR = Path(__file__).resolve().parent
if os.fspath(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, os.fspath(SCRIPT_DIR))

from release_guard import (
    CANONICAL_FIGURE_SHA256,
    EXPECTED_FIGURE_SIZE,
    IMMUTABLE_RELEASE_SHA256,
    MAX_FIGURE_BYTES,
    bind_output_dir_fd,
    check_no_forbidden_dashes,
    collect_protected_inodes,
    parse_strict_csv_bytes,
    parse_strict_float_token,
    publish_batch_safely,
    publish_bytes_safely,
    read_regular_file_bytes,
    require,
    require_finite_number,
    require_str,
    resolve_safe_path,
    sha256_hex,
    validate_png_full,
)

import numpy as np

_MPL_CACHE = tempfile.TemporaryDirectory()
atexit.register(_MPL_CACHE.cleanup)
os.environ["MPLCONFIGDIR"] = _MPL_CACHE.name
os.environ["XDG_CACHE_HOME"] = _MPL_CACHE.name

import matplotlib as mpl

mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.text import Text
from matplotlib.ticker import FormatStrFormatter
from PIL import Image

ROOT = SCRIPT_DIR.parent
OUT = ROOT / "figures"
DATA = ROOT / "data" / "extension_curve.csv"

FIG1_NAME = "fig1_rank4_ppt_landscape.png"
FIG2_NAME = "fig2_nonlmm_case3_and_dps_gap.png"
EXTENSION_CURVE_HEADERS: tuple[str, ...] = (
    "a",
    "noise_sdp",
    "status",
    "max_constraint_violation",
)
VALID_SDP_STATUSES: frozenset[str] = frozenset({"optimal", "optimal_inaccurate"})

A0 = 1105 / (2 * np.sqrt(5793313))
T0 = np.sqrt(5793313) / 3697
APEAK = 0.22518532830007966

INK, MID, GRID = "#152f46", "#40586b", "#dfe6eb"
BLUE, TEAL, ORANGE, MAG = "#165891", "#00776b", "#bc4d15", "#8a4072"

mpl.rcParams.update(
    {
        "font.family": "DejaVu Sans",
        "font.size": 10,
        "mathtext.fontset": "dejavusans",
        "axes.unicode_minus": False,
        "text.color": INK,
        "axes.labelcolor": INK,
        "axes.edgecolor": "#9eaeba",
        "xtick.color": MID,
        "ytick.color": MID,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "xtick.labelsize": 9,
        "ytick.labelsize": 9,
        "xtick.major.size": 3,
        "ytick.major.size": 3,
        "figure.dpi": 110,
    }
)


def _reject_bool_input(val: Any) -> None:
    if type(val) is bool or isinstance(val, np.bool_):
        raise ValueError("a must not contain bool values")
    if isinstance(val, np.ndarray):
        if val.dtype == np.bool_:
            raise ValueError("a array must not have bool dtype")
        if val.dtype == object:
            for item in val.flat:
                _reject_bool_input(item)
        return
    if type(val) in (list, tuple):
        for item in val:
            _reject_bool_input(item)
        return
    if type(val) not in (int, float) and not isinstance(val, np.number):
        raise ValueError(f"a must contain only int/float numbers, got {type(val).__name__}")


def exact_case3_noise(a: Any) -> Any:
    """Solve the Case 3 X-state quartic on the physical branch at |u| = |v|."""
    _reject_bool_input(a)
    arr = np.asarray(a, dtype=np.float64)
    if not np.all(np.isfinite(arr)):
        raise ValueError("a must contain only finite numbers")
    if np.any(arr < 0.0) or np.any(arr > 0.5):
        raise ValueError("a must lie in [0, 0.5]")
    lo, hi = np.zeros_like(arr), np.ones_like(arr)
    for _ in range(60):
        t = (lo + hi) / 2
        y = 2 * t * arr
        ok = 4 * t**4 * (1 - 4 * arr * arr) ** 2 <= (1 + y) * (1 - y) ** 3
        lo, hi = np.where(ok, t, lo), np.where(ok, hi, t)
    return 1 - lo


def verify_and_load_curve_data(
    raw_csv_path: str | Path,
    *,
    bytes_cache: dict[Path, bytes] | None = None,
) -> tuple[np.ndarray, np.ndarray]:
    """
    Perform full strict CSV and mathematical verification of extension_curve data
    BEFORE rendering or reporting --check-only success.
    """
    if type(raw_csv_path) is str:
        raw = read_regular_file_bytes(raw_csv_path, bytes_cache=bytes_cache)
        label = raw_csv_path
    elif isinstance(raw_csv_path, Path):
        raw = read_regular_file_bytes(raw_csv_path, bytes_cache=bytes_cache)
        label = os.fspath(raw_csv_path)
    else:
        raise ValueError(f"csv path must be str or Path, got {type(raw_csv_path).__name__}")

    rows = parse_strict_csv_bytes(raw, EXTENSION_CURVE_HEADERS, label=label)
    require(len(rows) == 136, f"{label}: release extension_curve.csv must contain all 136 SDP solves, got {len(rows)}")

    a_vals: list[float] = []
    est_vals: list[float] = []
    for idx, row in enumerate(rows, start=1):
        a_val = parse_strict_float_token(row[0], label=f"{label}[{idx}].a")
        est_val = parse_strict_float_token(row[1], label=f"{label}[{idx}].noise_sdp")
        status = row[2]
        viol = parse_strict_float_token(row[3], label=f"{label}[{idx}].max_constraint_violation")
        require_finite_number(a_val, "a", lo=0.0, hi=0.5)
        require_finite_number(est_val, "noise_sdp", lo=0.0, hi=1.0)
        require(status in VALID_SDP_STATUSES, f"{label}[{idx}]: invalid status {status!r}")
        require_finite_number(viol, "max_constraint_violation", lo=0.0, hi=1e-6)
        a_vals.append(a_val)
        est_vals.append(est_val)

    grid = np.array(a_vals, dtype=np.float64)
    estimate = np.array(est_vals, dtype=np.float64)

    require(bool(np.all(np.diff(grid) > 0.0)), f"{label}: a grid is not strictly increasing")
    require(float(grid[0]) == 0.0, f"{label}: a grid must start at 0.0")
    require(float(grid[-1]) == 0.5, f"{label}: a grid must end at 0.5")

    exact_vals = exact_case3_noise(grid)
    excess = estimate - exact_vals
    require(bool(np.max(excess) < 1e-6), f"{label}: SDP estimate exceeds exact threshold")
    require(abs(float(excess[0])) < 1e-6, f"{label}: a=0 SDP estimate deviates from exact threshold")
    require(bool(np.max(np.abs(excess)) < 0.02), f"{label}: SDP estimate deviates excessively from exact curve")
    require(
        sha256_hex(raw) == IMMUTABLE_RELEASE_SHA256["data/extension_curve.csv"],
        f"{label}: extension_curve.csv bytes do not match pinned 136-solve release dataset",
    )

    # Verify exact mathematical constants used in plotting
    t_peak = 1.0 - float(exact_case3_noise(APEAK))
    y_peak = 2.0 * t_peak * APEAK
    cubic_res = ((20.0 * y_peak + 16.0) * y_peak - 3.0) * y_peak - 1.0
    require(abs(cubic_res) < 1e-12, f"APEAK cubic residual check failed: {cubic_res}")
    y0 = 2.0 * float(T0) * float(A0)
    h0_sq = (float(T0) ** 2) * (1.0 - 4.0 * float(A0) ** 2) * 2.0
    require(
        abs(h0_sq**2 - (1.0 + y0) * ((1.0 - y0) ** 3)) < 1e-12,
        "Contact point (A0, T0) quartic check failed",
    )

    return grid, estimate


def panel(fig: Any, box: list[float], letter: str, title: str, subtitle: str) -> Any:
    ax = fig.add_axes(box)
    x, y, w, h = box
    fig.text(x, y + h + 0.103, letter, color=TEAL, fontsize=12, weight="bold")
    fig.text(x + 0.024, y + h + 0.103, title, fontsize=12, weight="bold")
    fig.text(x, y + h + 0.050, subtitle, fontsize=9.4, color=MID)
    ax.grid(axis="y", color=GRID, lw=0.75)
    ax.set_axisbelow(True)
    return ax


def point(ax: Any, x: float, y: float, color: str, marker: str = "o", size: int | float = 6) -> None:
    ax.plot(x, y, marker, ms=size, color=color, mec="white", mew=0.95, zorder=8, clip_on=False)


def label(
    ax: Any,
    xy: tuple[float, float],
    pos: tuple[float, float],
    text: str,
    color: str = INK,
    align: str = "left",
) -> None:
    ax.annotate(
        text,
        xy,
        xytext=pos,
        ha=align,
        va="center",
        color=color,
        fontsize=9,
        linespacing=1.35,
        zorder=7,
        arrowprops=dict(arrowstyle="-", color=color, shrinkA=3, shrinkB=4, lw=0.85),
        bbox=dict(facecolor="white", alpha=0.94, edgecolor="none", pad=1.6),
    )


def render_figure_to_png_bytes(fig: Any, stem: str) -> bytes:
    """Validate text hygiene & bounding boxes, render + quantize to PNG bytes, and verify PNG."""
    require_str(stem, "stem", non_empty=True)
    try:
        fig.canvas.draw()
        renderer = fig.canvas.get_renderer()
        for obj in fig.findobj(Text):
            if obj.get_visible() and obj.get_text():
                txt = obj.get_text()
                check_no_forbidden_dashes(txt, label=f"{stem}.text")
                box = obj.get_window_extent(renderer)
                if box.width and box.height:
                    require(
                        bool(fig.bbox.contains(box.x0, box.y0) and fig.bbox.contains(box.x1, box.y1)),
                        f"Text clipped outside figure bbox in {stem}: {txt!r}",
                    )
        raw_buf = io.BytesIO()
        fig.savefig(raw_buf, format="png", dpi=240, facecolor="white", metadata={"Software": "Matplotlib"})
    finally:
        plt.close(fig)

    raw_buf.seek(0)
    opt_buf = io.BytesIO()
    with Image.open(raw_buf) as im:
        rgb = im.convert("RGB")
        pal = rgb.quantize(colors=256, method=Image.Quantize.MEDIANCUT, dither=Image.Dither.NONE)
        pal.save(opt_buf, format="PNG", optimize=True, dpi=(240, 240))
    png_bytes = opt_buf.getvalue()

    validate_png_full(
        png_bytes,
        label=f"{stem}.png",
        expected_size=EXPECTED_FIGURE_SIZE,
        max_bytes=MAX_FIGURE_BYTES,
    )
    return png_bytes


def render_landscape() -> bytes:
    fig = plt.figure(figsize=(13.4, 5.7))
    a = panel(
        fig,
        [0.067, 0.16, 0.402, 0.64],
        "A",
        "Type I projectors at fixed spin overlap",
        "Sharp LMM boundary and exact projector examples",
    )
    s = np.linspace(0, 1, 1001)
    lo, hi = np.zeros_like(s), np.ones_like(s)
    for _ in range(60):
        t = (lo + hi) / 2
        ok = (2 - s) * t**2 + 2 * (s / 3) ** 1.5 * t**3 <= 1
        lo, hi = np.where(ok, t, lo), np.where(ok, hi, t)
    top = 1 - lo
    sec = 1 - 1 / np.sqrt(2 - s)
    cap = 1 - 1 / np.sqrt(2)

    a.set(
        xlim=(0, 1),
        ylim=(0, 0.33),
        xlabel=r"Spin overlap  $s = 4Q$",
        ylabel=r"White-noise threshold  $\lambda_*$",
    )
    a.set_yticks(np.arange(0, 0.31, 0.05))
    a.fill_between(s, sec, top, color="#e4f2f0")
    a.plot(s, top, color=TEAL, lw=2.2)
    a.plot(s, sec, color=BLUE, lw=1.9, ls=(0, (5, 2)))
    a.axhline(cap, color=INK, ls=(0, (4, 2)), lw=1.1)
    a.text(0.985, 0.301, "Type I supremum   0.292893", color=INK, ha="right", fontsize=9)
    a.axhline(0.2635, color=MAG, ls=(0, (2, 2)), lw=1)
    a.text(0.985, 0.270, "Qian-Zhang search   0.2635", color=MAG, ha="right", fontsize=9)

    near = (4 * 11520000 / 33177634560001, 1 - np.sqrt(66355269120002) / 11520002)
    crossing = (32 / 289, 1 - np.sqrt(34) / 8)
    tilted = (81 / 217, 1 - np.sqrt(217) / 17)
    shifts = (0.75, 3 - 2 * np.sqrt(2))
    for xy, mark, clr in [
        (near, "o", ORANGE),
        (crossing, "D", ORANGE),
        (tilted, "^", MAG),
        (shifts, "s", TEAL),
    ]:
        point(a, *xy, clr, mark, 7)

    label(a, near, (0.049, 0.314), "Near-planar probe", ORANGE)
    label(a, crossing, (0.045, 0.208), "Crossing (4, 0, 1, 1)\n0.271131", ORANGE)
    label(a, tilted, (0.12, 0.095), "Tilted, non-LMM\n0.133475", MAG)
    label(a, shifts, (0.68, 0.217), "Shifts UPB   0.171573", TEAL)
    a.text(0.975, 0.123, "Sharp LMM", color=TEAL, ha="right", weight="bold", fontsize=9)
    label(a, (0.81, 1 - 1 / np.sqrt(1.19)), (0.53, 0.049), "6D section", BLUE)

    b = panel(
        fig,
        [0.525, 0.16, 0.447, 0.64],
        "B",
        "White-noise thresholds by projector family",
        "Open circles mark unattained suprema. Filled circles mark attained maxima.",
    )
    b.set(xlim=(-0.36, 0.584), ylim=(-0.58, 5.58), xlabel=r"White-noise fraction  $\lambda$")
    b.set_yticks([])
    b.spines["left"].set_visible(False)
    b.spines["bottom"].set_bounds(0, 0.45)
    b.set_xticks(np.arange(0, 0.451, 0.1))
    for x in np.arange(0, 0.451, 0.1):
        b.axvline(x, color=GRID, lw=0.8, zorder=0)

    classes = [
        ("Type I   /   UPB", shifts[1], "0.171573", BLUE, True),
        ("Type I   /   all projectors", cap, "< 0.292893...", BLUE, False),
        ("Type II   /   Case 2 (a != 0)", cap, "< 0.292893...", TEAL, False),
        ("Type II   /   Case 3 max", float(exact_case3_noise(APEAK)), "0.348974", TEAL, True),
        ("Type II   /   (2, 2, 1)/3", 0.4, "0.400000", MID, True),
        ("Type II   /   Case 1 (LMM)", 1 - 1 / np.sqrt(3), "0.422650", TEAL, True),
    ]
    for i, (name, val, num, clr, filled) in enumerate(classes):
        y = 5 - i
        b.text(-0.355, y, name, va="center", fontsize=9.1)
        b.plot([0, val], [y, y], lw=4, color=clr, alpha=0.7, solid_capstyle="butt")
        b.plot(val, y, "o", ms=7, mec=clr, mew=1.7, mfc=clr if filled else "white")
        b.text(0.58, y, num, va="center", ha="right", fontsize=9.3, weight="bold", color=clr)

    fig.text(
        0.525,
        0.027,
        r"Open limits use $1-1/\sqrt{2}$. Overall projector maximum is $1-1/\sqrt{3}$ (general spectra open).",
        fontsize=8.8,
        color=MID,
    )
    return render_figure_to_png_bytes(fig, "fig1_rank4_ppt_landscape")


def render_gap(grid: np.ndarray, estimate: np.ndarray) -> bytes:
    fig = plt.figure(figsize=(13.4, 5.7))
    a = panel(
        fig,
        [0.069, 0.16, 0.39, 0.64],
        "A",
        "Non-LMM Type II projectors (Case 3)",
        r"Equal transverse weights $|u| = |v|$ and symmetric 3-site bias $a$",
    )
    b = panel(
        fig,
        [0.558, 0.16, 0.417, 0.64],
        "B",
        "White-noise ray gap near k = 7/6",
        r"Full-rank noisy state $\rho(t)$ on the ray  (vertical scale enlarged)",
    )
    x = np.linspace(0, 0.5, 3001)
    a.set(
        xlim=(0, 0.5),
        ylim=(0, 0.405),
        xlabel=r"Single-qubit bias  $a$",
        ylabel=r"White-noise threshold  $\lambda$",
    )
    a.plot(x, exact_case3_noise(x), lw=2.4, color=TEAL, label="Exact X-state threshold (CHK eq. 21)")
    a.plot(grid, estimate, color=ORANGE, lw=1.6, ls=(0, (4, 2.4)), label="Two-copy PPT estimate")
    point(a, APEAK, float(exact_case3_noise(APEAK)), INK, "o", 7)
    label(
        a,
        (APEAK, float(exact_case3_noise(APEAK))),
        (0.225, 0.382),
        "Peak   (0.225185, 0.348974)",
        INK,
        "center",
    )
    a.legend(
        loc="lower left",
        frameon=True,
        framealpha=1,
        edgecolor="none",
        borderaxespad=0.9,
        fontsize=9.1,
        handlelength=2.8,
    )
    a.text(0.024, 0.225, r"$H^4 = (1+y)(1-y)^3$", color=TEAL, fontsize=11.5)
    a.text(
        0.024,
        0.178,
        r"$\mathrm{Sym}^2(A),\ \mathrm{Sym}^2(B),\ \mathrm{Sym}^2(C)$ give the same bound.",
        fontsize=9.2,
        color=MID,
    )

    lo, hi = A0 - 0.011, A0 + 0.011
    x = np.linspace(lo, hi, 501)
    t = 1 - exact_case3_noise(x)
    b.set(
        xlim=(lo, hi),
        ylim=(0.65078, 0.65234),
        xlabel=r"Single-qubit bias  $a$",
        ylabel=r"Visibility  $t = 1 - \lambda$",
    )
    b.set_xticks([0.22, 0.225, 0.23, 0.235, 0.24])
    b.yaxis.set_major_formatter(FormatStrFormatter("%.4f"))
    b.fill_between(x, t, 0.65234, color="#fdf1e9")
    b.plot(x, t, color=TEAL, lw=2.3)
    b.plot(grid, 1 - estimate, lw=1.9, ls=(0, (4, 2.4)), color=ORANGE)
    b.axvline(A0, color=MID, lw=0.9, ls=(0, (2, 3)))
    b.plot([A0, A0], [T0, T0 * 1.001], lw=2.5, color=INK)
    point(b, A0, T0, TEAL, "o", 7)
    point(b, A0, 1.001 * T0, INK, "D", 8)
    b.text(lo + 0.00055, 0.652225, "Two-copy PPT estimate", color=ORANGE, fontsize=9.2, weight="bold")
    b.text(lo + 0.00055, 0.65158, "Entangled", color=ORANGE, weight="bold", fontsize=10)
    b.text(lo + 0.00055, 0.65145, r"$H^4 > (1+y)(1-y)^3$", color=ORANGE, fontsize=9)
    b.text(A0 + 0.00065, 0.65173, r"Exact PPT extension for noisy $\rho(t_1)$", fontsize=9.1, weight="bold")
    b.text(A0 + 0.00065, 0.65158, r"$t_1 = (1001/1000)\,t_0$", fontsize=9.8)
    b.text(A0 + 0.00065, 0.65127, r"Proved ray gap  $\geq t_0/1000$", color=INK, fontsize=9.2)
    b.text(lo + 0.00055, 0.65086, r"Contact   $t_0 = \sqrt{5793313}/3697$", color=TEAL, fontsize=9.4)
    b.text(A0 + 0.00065, 0.65086, r"$a = 0.229546$ at $k = 7/6$", color=MID, fontsize=9)

    fig.text(
        0.069,
        0.027,
        "Dashed curves are numerical SDP estimates. Diamond marks an exact Q[i] extension for full-rank noisy rho(t_1) on the ray.",
        color=MID,
        fontsize=8.9,
    )
    return render_figure_to_png_bytes(fig, "fig2_nonlmm_case3_and_dps_gap")


def _parse_cli_args(argv: list[str]) -> dict[str, Any]:
    """Parse raw CLI strings without premature Path normalization."""
    check_only = False
    selftest = False
    output_dir: str | None = None
    output_file: str | None = None
    data_path: str | None = None
    figure_choice: str | None = None

    i = 0
    n = len(argv)
    while i < n:
        arg = argv[i]
        require_str(arg, "cli_arg")
        if arg == "--check-only":
            check_only = True
            i += 1
        elif arg == "--selftest":
            selftest = True
            i += 1
        elif arg == "--output-dir":
            require(i + 1 < n, "--output-dir requires a directory argument")
            output_dir = argv[i + 1]
            i += 2
        elif arg.startswith("--output-dir="):
            output_dir = arg[len("--output-dir=") :]
            i += 1
        elif arg in ("-o", "--output"):
            require(i + 1 < n, f"{arg} requires a file path argument")
            output_file = argv[i + 1]
            i += 2
        elif arg.startswith("--output="):
            output_file = arg[len("--output=") :]
            i += 1
        elif arg == "--data":
            require(i + 1 < n, "--data requires a CSV path argument")
            data_path = argv[i + 1]
            i += 2
        elif arg.startswith("--data="):
            data_path = arg[len("--data=") :]
            i += 1
        elif arg == "--figure":
            require(i + 1 < n, "--figure requires one of: all, fig1, fig2")
            figure_choice = argv[i + 1]
            i += 2
        elif arg.startswith("--figure="):
            figure_choice = arg[len("--figure=") :]
            i += 1
        else:
            raise ValueError(f"Unknown CLI argument: {arg!r}")

    if selftest and (check_only or output_dir is not None or output_file is not None or data_path is not None):
        raise ValueError("--selftest cannot be combined with other options")
    if output_dir is not None and output_file is not None:
        raise ValueError("--output-dir and -o/--output are mutually exclusive")
    if check_only and (output_dir is not None or output_file is not None):
        raise ValueError("--check-only cannot be combined with --output-dir or -o/--output")
    if figure_choice is not None and figure_choice not in ("all", "fig1", "fig2"):
        raise ValueError(f"--figure must be all, fig1, or fig2, got {figure_choice!r}")

    return {
        "check_only": check_only,
        "selftest": selftest,
        "output_dir": output_dir,
        "output_file": output_file,
        "data_path": data_path,
        "figure_choice": figure_choice,
    }


def run_selftest() -> None:
    print("=== MAKE_FIGURES SELFTEST ===")

    def expect_err(label_name: str, fn: Any) -> None:
        try:
            fn()
        except ValueError:
            return
        raise ValueError(f"Selftest failed to reject: {label_name}")

    # 1. Verify mathematical check rejects bad CSV BEFORE rendering
    with tempfile.TemporaryDirectory() as td:
        base = resolve_safe_path(td, must_exist=True, expect_dir=True)
        bad_hdr = base / "bad_hdr.csv"
        bad_hdr.write_bytes(b"wrong,noise_sdp,status,max_constraint_violation\n0.0,0.2,optimal,0.0\n0.5,0.0,optimal,0.0\n")
        expect_err("bad_csv_header", lambda: verify_and_load_curve_data(os.fspath(bad_hdr)))

        bad_ml = base / "bad_ml.csv"
        bad_ml.write_bytes(b'a,noise_sdp,status,max_constraint_violation\n"0.0\n1",0.2,optimal,0.0\n0.5,0.0,optimal,0.0\n')
        expect_err("bad_csv_multiline", lambda: verify_and_load_curve_data(os.fspath(bad_ml)))

        bad_bound = base / "bad_bound.csv"
        bad_bound.write_bytes(
            b"a,noise_sdp,status,max_constraint_violation\n"
            b"0.0,0.9,optimal,0.0\n"
            b"0.5,0.0,optimal,0.0\n"
        )
        expect_err("bad_csv_math_violation", lambda: verify_and_load_curve_data(os.fspath(bad_bound)))

        # 2. Verify canonical data loads cleanly and renders exact canonical PNGs
        grid, estimate = verify_and_load_curve_data(DATA)
        fig1_bytes = render_landscape()
        fig2_bytes = render_gap(grid, estimate)
        require(
            sha256_hex(fig1_bytes) == CANONICAL_FIGURE_SHA256[FIG1_NAME],
            "Rendered fig1 does not match pinned canonical SHA-256",
        )
        require(
            sha256_hex(fig2_bytes) == CANONICAL_FIGURE_SHA256[FIG2_NAME],
            "Rendered fig2 does not match pinned canonical SHA-256",
        )

        prot = collect_protected_inodes(ROOT)

        # 3. Canonical PNG protection: refuse to overwrite with altered bytes (exact & mixed-case)
        altered = fig1_bytes[:-1] + bytes([fig1_bytes[-1] ^ 0xFF])
        expect_err(
            "refuse_overwrite_canonical_exact",
            lambda: publish_bytes_safely(
                os.fspath(ROOT / "figures" / FIG1_NAME),
                altered,
                repo_root=ROOT,
                protected_inodes=prot,
            ),
        )
        expect_err(
            "refuse_overwrite_canonical_mixed_case",
            lambda: publish_bytes_safely(
                os.fspath(ROOT / "figures" / FIG1_NAME.upper()),
                altered,
                repo_root=ROOT,
                protected_inodes=prot,
            ),
        )

        # 4. Block non-canonical in-repo targets & in-repo .git
        expect_err(
            "block_in_repo_extra",
            lambda: publish_bytes_safely(
                os.fspath(ROOT / "figures" / "extra.png"),
                fig1_bytes,
                repo_root=ROOT,
                protected_inodes=prot,
            ),
        )
        expect_err(
            "block_in_repo_git",
            lambda: publish_bytes_safely(
                os.fspath(ROOT / ".git" / "evil.png"),
                fig1_bytes,
                repo_root=ROOT,
                protected_inodes=prot,
            ),
        )

        # 5. Block existing external .git and .GIT (both ancestor and tail)
        ext_git = base / ".git"
        ext_git.mkdir()
        expect_err(
            "block_ext_git_ancestor",
            lambda: publish_bytes_safely(
                os.fspath(ext_git / "out.png"),
                fig1_bytes,
                repo_root=ROOT,
                protected_inodes=prot,
            ),
        )
        expect_err(
            "block_ext_git_tail",
            lambda: publish_bytes_safely(
                os.fspath(base / "sub" / ".git"),
                fig1_bytes,
                repo_root=ROOT,
                protected_inodes=prot,
            ),
        )
        ext_upper = base / "other" / ".GIT"
        ext_upper.mkdir(parents=True)
        expect_err(
            "block_ext_GIT_ancestor",
            lambda: publish_bytes_safely(
                os.fspath(ext_upper / "out.png"),
                fig1_bytes,
                repo_root=ROOT,
                protected_inodes=prot,
            ),
        )
        expect_err(
            "block_ext_GIT_tail",
            lambda: publish_bytes_safely(
                os.fspath(base / "other" / ".GIT"),
                fig1_bytes,
                repo_root=ROOT,
                protected_inodes=prot,
            ),
        )

        # 6. Block trailing slash / dot and symlinks on external outputs
        ext_out = base / "out_ok"
        ext_out.mkdir()
        expect_err(
            "block_trailing_slash",
            lambda: publish_bytes_safely(
                os.fspath(ext_out / "fig1.png") + "/",
                fig1_bytes,
                repo_root=ROOT,
                protected_inodes=prot,
            ),
        )
        sym_dir = base / "sym_out"
        os.symlink(os.fspath(ext_out), os.fspath(sym_dir))
        expect_err(
            "block_symlink_output_dir",
            lambda: publish_bytes_safely(
                os.fspath(sym_dir / "fig1.png"),
                fig1_bytes,
                repo_root=ROOT,
                protected_inodes=prot,
            ),
        )

        # 7. Clean external atomic publish succeeds and verifies
        written = publish_bytes_safely(
            os.fspath(ext_out / FIG1_NAME),
            fig1_bytes,
            repo_root=ROOT,
            protected_inodes=prot,
        )
        require(sha256_hex(read_regular_file_bytes(written)) == CANONICAL_FIGURE_SHA256[FIG1_NAME], "External publish hash mismatch")

    print("  PASS make_figures selftest (data math check, canonical protection, .git/.GIT blocking, atomic publish)")


def main(argv: list[str] | None = None) -> int:
    opts = _parse_cli_args(list(sys.argv[1:] if argv is None else argv))
    if opts["selftest"]:
        run_selftest()
        return 0

    data_input: str | Path = opts["data_path"] if opts["data_path"] is not None else DATA
    # Always perform full mathematical verification of CSV data BEFORE rendering
    grid, estimate = verify_and_load_curve_data(data_input)

    figure_choice = opts["figure_choice"]
    output_file = opts["output_file"]
    output_dir = opts["output_dir"]
    check_only = opts["check_only"]

    if output_file is not None:
        if figure_choice == "all":
            raise ValueError("-o/--output writes a single figure; use --figure fig1 or --figure fig2")
        if figure_choice is None:
            tail = output_file.rstrip("/").split("/")[-1].lower()
            figure_choice = "fig2" if "fig2" in tail else "fig1"
        targets = [figure_choice]
    else:
        targets = ["fig1", "fig2"] if figure_choice in (None, "all") else [figure_choice]

    rendered: dict[str, bytes] = {}
    if "fig1" in targets:
        rendered[FIG1_NAME] = render_landscape()
    if "fig2" in targets:
        rendered[FIG2_NAME] = render_gap(grid, estimate)

    if check_only:
        for fname, payload in rendered.items():
            actual = sha256_hex(payload)
            pinned = CANONICAL_FIGURE_SHA256[fname]
            status = "CANONICAL-MATCH" if actual == pinned else "DIFFERS-FROM-CANONICAL"
            print(
                f"CHECK-ONLY {fname}: {EXPECTED_FIGURE_SIZE}, "
                f"{len(payload)} bytes ({len(payload) / 1024:.1f} KB), sha256={actual} [{status}]"
            )
            require(actual == pinned, f"Rendered figure {fname} digest drifted from pinned SHA-256")
        return 0

    prot_inodes = collect_protected_inodes(ROOT)

    if output_file is not None:
        fname = FIG1_NAME if targets[0] == "fig1" else FIG2_NAME
        payload = rendered[fname]
        published = publish_bytes_safely(
            output_file,
            payload,
            repo_root=ROOT,
            protected_inodes=prot_inodes,
        )
        print(
            f"{published.name}: {EXPECTED_FIGURE_SIZE}, "
            f"{len(payload)} bytes ({len(payload) / 1024:.1f} KB)"
        )
        return 0

    if output_dir is not None:
        dir_fd, resolved_dir, _ = bind_output_dir_fd(output_dir, allow_create=True, repo_root=ROOT)
        os.close(dir_fd)
        batch_items = [(os.fspath(resolved_dir / fname), payload) for fname, payload in rendered.items()]
        published_paths = publish_batch_safely(
            batch_items,
            repo_root=ROOT,
            protected_inodes=prot_inodes,
        )
        for published, (_, payload) in zip(published_paths, batch_items):
            print(
                f"{published.name}: {EXPECTED_FIGURE_SIZE}, "
                f"{len(payload)} bytes ({len(payload) / 1024:.1f} KB)"
            )
        return 0

    batch_items = [(os.fspath(OUT / fname), payload) for fname, payload in rendered.items()]
    published_paths = publish_batch_safely(
        batch_items,
        repo_root=ROOT,
        protected_inodes=prot_inodes,
    )
    for published, (_, payload) in zip(published_paths, batch_items):
        print(
            f"{published.name}: {EXPECTED_FIGURE_SIZE}, "
            f"{len(payload)} bytes ({len(payload) / 1024:.1f} KB)"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
