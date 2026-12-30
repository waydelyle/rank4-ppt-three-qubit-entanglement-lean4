#!/usr/bin/env python3
"""
Rebuild both publication PNG figures from data/extension_curve.csv.
Produces crisp high-DPI PNGs (<= 250 KB each) with zero em/en dashes.
"""

import csv
import os
import sys
import tempfile
from pathlib import Path

for key in (
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "MKL_NUM_THREADS",
    "RAYON_NUM_THREADS",
    "NUMEXPR_NUM_THREADS",
):
    os.environ[key] = "1"
sys.dont_write_bytecode = True

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "figures"
DATA = ROOT / "data" / "extension_curve.csv"

A0 = 1105 / (2 * np.sqrt(5793313))
T0 = np.sqrt(5793313) / 3697
APEAK = 0.22518532830007966


def exact_case3_noise(a):
    """Solve the Case 3 X-state quartic on the physical branch at |u| = |v|."""
    a = np.asarray(a)
    lo, hi = np.zeros_like(a), np.ones_like(a)
    for _ in range(60):
        t = (lo + hi) / 2
        y = 2 * t * a
        ok = 4 * t**4 * (1 - 4 * a * a) ** 2 <= (1 + y) * (1 - y) ** 3
        lo, hi = np.where(ok, t, lo), np.where(ok, hi, t)
    return 1 - lo


cache = tempfile.TemporaryDirectory()
os.environ["MPLCONFIGDIR"] = cache.name
os.environ["XDG_CACHE_HOME"] = cache.name

import matplotlib as mpl

mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.text import Text
from matplotlib.ticker import FormatStrFormatter
from PIL import Image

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


def panel(fig, box, letter, title, subtitle):
    ax = fig.add_axes(box)
    x, y, w, h = box
    fig.text(x, y + h + 0.103, letter, color=TEAL, fontsize=12, weight="bold")
    fig.text(x + 0.024, y + h + 0.103, title, fontsize=12, weight="bold")
    fig.text(x, y + h + 0.050, subtitle, fontsize=9.4, color=MID)
    ax.grid(axis="y", color=GRID, lw=0.75)
    ax.set_axisbelow(True)
    return ax


def point(ax, x, y, color, marker="o", size=6):
    ax.plot(x, y, marker, ms=size, color=color, mec="white", mew=0.95, zorder=8, clip_on=False)


def label(ax, xy, pos, text, color=INK, align="left"):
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


def save(fig, stem):
    fig.canvas.draw()
    renderer = fig.canvas.get_renderer()
    for obj in fig.findobj(Text):
        if obj.get_visible() and obj.get_text():
            txt = obj.get_text()
            assert "\u2013" not in txt and "\u2014" not in txt, f"Forbidden dash in {txt!r}"
            box = obj.get_window_extent(renderer)
            if box.width and box.height:
                assert fig.bbox.contains(box.x0, box.y0) and fig.bbox.contains(box.x1, box.y1), txt
    OUT.mkdir(parents=True, exist_ok=True)
    path = OUT / (stem + ".png")
    fig.savefig(path, dpi=240, facecolor="white", metadata={"Software": "Matplotlib"})
    plt.close(fig)

    # Optimize PNG via Pillow palette quantization (256 colors, crisp anti-aliased graphics, <= 250 KB)
    with Image.open(path) as im:
        rgb = im.convert("RGB")
        pal = rgb.quantize(colors=256, method=Image.Quantize.MEDIANCUT, dither=Image.Dither.NONE)
        pal.save(path, format="PNG", optimize=True, dpi=(240, 240))
    size_bytes = path.stat().st_size
    with Image.open(path) as im:
        print(f"{path.name}: {im.size}, {size_bytes} bytes ({size_bytes / 1024:.1f} KB)")
    assert size_bytes <= 250 * 1024, f"{path.name} exceeds 250 KB: {size_bytes} bytes"


def landscape():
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
    save(fig, "fig1_rank4_ppt_landscape")


def gap():
    with DATA.open() as f:
        samples = list(csv.DictReader(f))
    grid, estimate = np.array([(float(r["a"]), float(r["noise_sdp"])) for r in samples]).T
    assert np.all(np.diff(grid) > 0) and grid[0] == 0 and grid[-1] == 0.5
    assert np.max(estimate - exact_case3_noise(grid)) < 1e-6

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
    point(a, APEAK, exact_case3_noise(APEAK), INK, "o", 7)
    label(a, (APEAK, exact_case3_noise(APEAK)), (0.225, 0.382), "Peak   (0.225185, 0.348974)", INK, "center")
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
    save(fig, "fig2_nonlmm_case3_and_dps_gap")


if __name__ == "__main__":
    landscape()
    gap()
