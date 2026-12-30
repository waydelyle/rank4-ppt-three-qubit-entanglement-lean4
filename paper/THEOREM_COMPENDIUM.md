# White-Noise Separability Thresholds for Three-Qubit Rank-4 PPT Projectors: Theorem Compendium

**Author:** Wayde Lyle, Independent (Isle of Man), ORCID `0009-0002-3379-4540`

## Abstract

An orthogonal projector of rank four on three qubits, divided by four, need not have maximally mixed one-qubit reductions. We determine the largest full-separability white-noise thresholds over all three-qubit rank-4 positive-partial-transpose (PPT) projectors with no locally maximally mixed (LMM) restriction, and we establish bounds for two unequal-spectrum Type II filter subclasses. In the entangled Type I class, every rank-4 PPT projector satisfies \(\lambda_* < 1 - 1/\sqrt{2}\) strictly, with \(1 - 1/\sqrt{2}\) as the unattained supremum even within the non-LMM Type I projector subclass. In Type II, exhausting all local filters that preserve the projector condition classifies entangled projectors into three exhaustive normal-form families up to local unitaries and qubit permutations (containing infinitely many local-unitary orbits). After axis relabelling, every Type II normal form is a three-qubit X-state with equal anti-diagonal magnitudes; specializing the three-qubit X-state separability theorem of Han and Kye (2016) and Chen, Han, and Kye (2017) yields the exact criteria for all three families. Optimizing over the non-LMM families yields the attained maximum \(0.34897411054013900669432628960942317744318487907599\) (rounded to 50 decimal places, defined by the unique positive root of \(20y^3 + 16y^2 - 3y - 1 = 0\)), while the overall Type II projector maximum remains \(1 - 1/\sqrt{3}\) (known from Cianciaruso, Bromley, and Adesso 2015). At \(k = 7/6\) in Case 3, an exact \(16 \times 16\) matrix over \(\mathbb{Q}[i]\) proves a strict symmetric-extension (DPS) gap for the full-rank noisy mixture \(\rho(t_1)\) on the white-noise ray of the rank-4 PPT projector across all 16 partial transposes. We also give an exact six-dimensional section separability criterion, the sharp fixed-invariant bound for LMM Type I projectors, two unequal-spectrum filter bounds for Type II states, and an accompanying `Init`-only Lean 4.36.0 library (547 explicit theorems, 748 total explicit declarations) formalizing selected algebraic, separability, and certificate results. The unrestricted unequal-spectrum question remains open.

## 1. Conventions and inputs

Work on \((\mathbb{C}^2)^{\otimes 3}\) in order \(ABC\). Juxtaposed letters are Pauli tensor factors, \(\sigma = (X, Y, Z)\), and \([v] = v v^\dagger\). PPT means positive semidefinite after every partial transpose. Full separability means membership in the convex hull of product states. For a trace-one state put
\[
 \rho(t) = t \rho + (1 - t) I_8 / 8,\qquad
 t_* = \max\{t \in [0, 1] : \rho(t)\text{ is fully separable}\},\qquad
 \lambda_* = 1 - t_* .
\]
Compactness and convexity give a closed visibility interval starting at zero. An already separable state has \(\lambda_* = 0\) and is set aside before invoking entangled-state classification. A projector state means \(\rho = P/4\) with \(P^2 = P = P^\dagger\) of rank four. LMM means each single-site marginal is \(I_2 / 2\).

Write \(8\rho = \sum_W c_W W\) in Pauli words including the identity. With \(E = (iY)^{\otimes 3}\), the spin-flip overlap is
\[
 Q = -\operatorname{Tr}(\rho^T E \rho E)
   = \tfrac{1}{8} \sum_W (-1)^{\mathrm{wt}(W)} c_W^2.
\]
Spin flip changes the sign of each nonidentity local Pauli and the words are trace orthogonal. Determinant-one product filters preserve the unnormalized overlap by \(S^T (iY) S = iY\) locally; normalizing divides it by the squared trace. Following the Type I / Type II split and invariant introduced by Garberg, Irgens, and Myrheim [1] and developed in the SLOCC classification of Cheng and Chen [2], for entangled rank-4 PPT states we use Type I for \(Q > 0\) and Type II for \(Q = 0\). The invariant alone does not imply entanglement. For LMM projectors, purity gives \(\sum_{\mathrm{wt} \ge 2} c_W^2 = 1\), hence
\[
 s = 4Q = \sum_{\mathrm{wt} = 2} c_W^2 \in [0, 1].
\]

We use two orbit normal-form inputs from Qian and Zhang [3] within the classification of Garberg, Irgens, and Myrheim [1] and Cheng and Chen [2]: Theorem 16(b) of [3] gives a real source invariant under each local transpose for Type I up to invertible product filtering, and Proposition 17 of [3] (compare Theorem 20 of [2]) gives a Bell-block source with four pure qubit rays for Type II. For Type II separability criteria we explicitly specialize the three-qubit X-state separability theorem of Han and Kye [4, Theorem 4.1] and Chen, Han, and Kye [5, Theorems 2.1 and 3.2, eq. (21)]. We state the precise separability criterion used from McBee [6] in Section 5, and we also use the two-qubit PPT criterion [15]. Local unitaries preserve the white-noise ray; invertible product filters preserve full separability in both directions, though they generally change the ray.

## 2. A compatibility bound and Type I projectors

### Lemma 1. Noisy binary-ensemble common refinement

Suppose two pairs of positive qubit matrices have the same sum. Apply
\(D_t(M) = tM + (1 - t)\operatorname{Tr}(M) I / 2\)
to every term. At \(t_c = 1/\sqrt{2}\) the resulting pairs are row and column sums of a common positive \(2 \times 2\) array of matrices. For a normalized sum of Bloch radius in a compact subinterval of \((0, 1)\) the conclusion holds uniformly a little above \(t_c\).

**Relation to standard qubit joint-measurability literature.** Compatibility of two depolarized binary qubit observables at visibility \(1/\sqrt{2}\) is a classical topic in quantum measurement theory; see Busch [7], Heinosaari, Reitzner, and Stano [8], Wolf, Perez-Garcia, and Fernandez [9], Yu, Liu, Li, and Oh [10], Quintino, Vertesi, and Brunner [11], and Uola et al. [12]. At \(R = I/2\) (unbiased sum), the threshold \(t_c = 1/\sqrt{2}\) matches the well-known two-setting qubit joint-measurability bound (for instance Busch [7] and Heinosaari, Reitzner, and Stano [8]). For biased sums \(R = (I + rZ)/2\) with \(0 < r < 1\), the whitened observables \(L_t(U), L_t(V)\) acquire correlated scalar biases and anisotropic Bloch shrinkage; below we give a self-contained proof establishing an explicit positive polynomial slack \(x(1-x)^2 > 0\) at \(t = 1/\sqrt{2}\) for all nonscalar involutions when \(0 < r < 1\), which yields the uniform strict compatibility above \(t_c\) on compact subintervals of \((0, 1)\) needed for Lemma 2.

**Proof.** The zero sum is trivial. A rank-one sum has scalar refinements on its support. Otherwise normalize and rotate the sum to \(R = (I + rZ)/2\), \(0 \le r < 1\). The first pair equals \(R^{1/2}(I \pm U)R^{1/2}/2\) for a Hermitian contraction \(U\), and similarly for \(V\). After the channel, conjugate by \(D_t(R)^{-1/2}\). The two observables to be jointly measured are \(L_t(U), L_t(V)\), where
\[
 L_t(U) = D_t(R)^{-1/2} D_t(R^{1/2} U R^{1/2}) D_t(R)^{-1/2}.
\]

For Hermitian contractions \(A, B\), joint measurability is equivalent to
\[
 \|c A \otimes Z + s B \otimes X\| \le 1 \qquad (c^2 + s^2 = 1). \tag{1}
\]
Indeed a joint measurement \(G_{ab}\), \(a, b = \pm 1\), gives positivity of \(I + c A \otimes Z + s B \otimes X\) by summing \(G_{ab} \otimes (I + a c Z + b s X)\), and signs may be reversed. Conversely \(K_0 = G_{++} + G_{--}\) must satisfy
\(K_0 \ge \pm (A + B)/2,\ I - K_0 \ge \pm (A - B)/2\), which also reconstructs the four effects by half sums and differences. Approximate feasibility bounds \(K_0\) above and below, so infeasibility has strictly positive distance. Separation of the affine constraints from the positive cones gives positive multipliers \(C_\pm, D_\pm\) with \(C_+ + C_- = D_+ + D_- = K\) (the free \(K_0\) coefficient vanishes) and
\[
 \operatorname{Tr}\big((C_+ - C_-)(A + B)/2 + (D_+ - D_-)(A - B)/2\big) > \operatorname{Tr} K.
\]
Whiten the two differences by \(K^{-1/2}\) on its support, obtaining contractions \(S, T\) extended by zero. The left side is the expectation of \(A \otimes (S + T)^T/2 + B \otimes (S - T)^T/2\) in the unnormalized vector \((\sqrt{K} \otimes I)\sum_i |ii\rangle\) of squared norm \(\operatorname{Tr} K\). By spectral convex decomposition the strict violation persists for some Hermitian involutions \(S, T\). Their transposed half sum and difference anticommute, and their squares add to \(I\). Split by the eigenspaces of the first square, invariant under both. On each block the squares are \(c^2 I, s^2 I\). A zero component is harmless by contractivity. Otherwise the normalized second involution pairs the two eigenspaces of the first isometrically, producing copies of \(Z, X\). This contradicts (1).

The unital positive map \(L_t\) preserves contractions. It suffices by convexity to treat involutions \(U, V\), with scalar cases automatic. Write \(U = u \cdot \sigma, V = v \cdot \sigma\) for unit vectors. At \(t = t_c\) direct multiplication gives
\[
 x = \frac{r^2}{2 - r^2},\quad p = \frac{1 - x}{2},\quad d = \sqrt{x(1 + x)/2},\quad
 J = \operatorname{diag}(\sqrt{p}, \sqrt{p}, \sqrt{p(1 - x)}),\quad
 L_{t_c}(U) = d u_z I + (J u) \cdot \sigma .
\]
Put \(P = c^2 u u^T + s^2 v v^T,\ e = e_z,\ m = e^T P e,\ q = p + x^2 m\). Squaring the operator in (1) gives
\[
 q I + 2 d (J P e) \cdot \sigma \otimes I - 2 c s (J u \times J v) \cdot \sigma \otimes Y .
\]
The two nonscalar terms anticommute since \(J P e \in \operatorname{span}(J u, J v)\). Thus the squared norm is
\(q + 2\sqrt{d^2 |J P e|^2 + c^2 s^2 |J u \times J v|^2}\).
First \(0 \le P \le I\) gives
\[
 |J P e|^2 = p (e^T P^2 e - x m^2) \le p m (1 - x m).
\]
Second, for nonparallel vectors let \(n = (u \times v)/|u \times v|\). The cofactor matrix of \(J\) is \(p\,\operatorname{diag}(\sqrt{1 - x}, \sqrt{1 - x}, 1)\), so
\[
 |J u \times J v|^2 = p^2 |u \times v|^2 [1 - x(1 - n_z^2)] \le p^2 (1 - x m)
\]
because \(P \le I - n n^T\). Parallel vectors give zero. Now \(4 c^2 s^2 \le 1\) and, for \(0 \le x < 1\),
\[
 1 - q = (1 + x - 2 x^2 m)/2 \ge (1 - x)(1 + 2x)/2 > 0.
\]
The exact gap identity (formally verified in Lean 4) is
\[
 4[(1 - q)^2 - 4(d^2 p m + p^2 / 4)(1 - x m)] - x(1 - x)^2
 = x(1 - m)[(1 - x)(x + 3) + 4 x (1 - m)] \ge 0.
\]
This proves (1), strictly for the nonscalar involutions when \(0 < r < 1\). Compactness of the directions and circle, and continuity of whitening, give the asserted uniform improvement. Scalar involutions stay compatible for every \(t\). Undo the conjugation and normalization. \(\square\)

### Lemma 2. Four orthogonal columns with real BC factors

Let \(P = \sum_{i=1}^4 [x_i] \otimes [u_i]\) be a projector with orthonormal tensor columns, unit factors, distinct complex qubit rays \(x_i\), and real \(u_i \in \mathbb{R}^4\). Assume \(P^{T_B} = P\). Then \(P/4\) is fully separable after mixing at \(t_c\), and at some larger visibility if it is non-LMM.

**Proof.** With \(F = (iY) \otimes (iY)\), put \(f(w) = w^T F w\). Directly for real \(w\),
\[
 [w] - [w]^{T_B} = \tfrac{1}{2} f(w) F,\qquad
 \left(\sum_i A_i \otimes [w_i]\right)^{T_B} = \sum_i A_i \otimes [w_i]
 \iff \sum_i f(w_i) A_i = 0. \tag{2}
\]
This is the cancellation in [3, Eq. (9)]. The scalar is twice the determinant of the reshaped vector; its vanishing characterizes product rays.

Nonorthogonal \(u_i, u_j\) require \(x_i \perp x_j\). Each ray has at most one such partner, so the overlap graph is a matching. If \(z = |u_1^T u_2| = 1\), the first two terms give \(I \otimes [u_1]\), and (2) gives \(f_1 I + f_3 [x_3] + f_4 [x_4] = 0\) with \(f_i = f(u_i)\). If \(f_1 = 0\), both remaining coefficients vanish by independence. Otherwise the invertible two-column matrix \((x_3, x_4)\) must have diagonal Gram matrix, by congruencing this equality with its inverse. Thus \(x_3 \perp x_4,\ f_3 = f_4 = -f_1\). Each \([u_1] + [u_j]\), \(j = 3, 4\), is positive and \(T_B\)-invariant, hence separable on BC. Pairing it with \([x_j]\) proves full separability at \(t = 1\). This degeneracy is impossible for an invertible BC column matrix.

The remaining orthogonal blocks span BC. In \(P(t) = t P + (1 - t) I_8 / 2\) a singleton keeps its BC vector and scales its A Bloch vector by \(t\). For a matched pair choose signs with overlap \(0 < z < 1\). In its real orthonormal sum and difference basis the coordinates are \((\sqrt{(1 + z)/2}, \pm \sqrt{(1 - z)/2})\), with opposite A directions \(\pm n\). The block equals
\[
 [I \otimes (I + t z Z) + t\sqrt{1 - z^2} (n \cdot \sigma) \otimes X]/2 .
\]
It is \(\sum_{\pm} A_\pm \otimes [w_\pm]\) with \(w_\pm\) given by the same coordinates at \(t z\), and trace-one \(A_\pm\) of Bloch vectors \(\pm t\sqrt{1 - z^2}\, n / \sqrt{1 - t^2 z^2}\). Their lengths are below \(t\) for \(0 < t < 1\).

Remove product terms with \(f_i = f(w_i) = 0\). Equation (2) equates the positive and negative groups of \(|f_i| A_i\). A singleton against any group refines trivially. In the two-against-two case divide all Bloch vectors by \(t\), preserving positivity and the linear equality. At \(t_c\), Lemma 1 supplies a common refinement \(G_{ij}\) after restoring the factor \(t_c\). Use
\[
 G_{ij} \otimes \left([w_i]/|f_i| + [w_j]/|f_j|\right)
\]
for each pair of opposite signs. The parenthesis is PPT by (2), hence two-qubit separable. Summing recovers the required terms.

For strictness suppose separability fails along \(t_n \downarrow t_c\). Pass to a fixed two-against-two partition and divide each side by its common total mass before taking limits. The enlarged Bloch vectors have distinct directions and positive lengths even if some weights tend to zero. A pure common limit is impossible, since both sides would need the same pure ray. Interior nonzero radius contradicts the uniform improvement in Lemma 1.

At radius zero both masses on each side are positive and the directions antipodal. With no overlaps the BC vectors are an orthonormal basis and the four A directions sum to zero, giving LMM. Otherwise one enlarged term is mixed. Label it first. Its limiting effect \(2 p_1 A_1\) has rank two at common sum \(I/2\). Both observables are nonscalar because each first effect has a nonzero Bloch component. For eigenvalues \(-1 < b < a \le 1\) of the first observable,
\[
 U = \tfrac{1 + b}{2} I + \tfrac{1 - a}{2}(-I) + \tfrac{a - b}{2} Z_U
\]
with a traceless involution \(Z_U\). The second observable assigns positive weight to its traceless involution \(Z_V\). At \(R = I/2\), \(L_{t_c} = D_{t_c}\). The combination \(I, Z_V\) has norm \(\sqrt{c^2 + s^2/2} < 1\) for \(s \ne 0\) in (1), and all other combinations have norm at most one. At \(s = 0\) use \(\|D_{t_c}(U)\| < 1\) by the two distinct eigenvalues. Uniform strictness on the circle and continuity now give compatibility at \(t_n\) for all large \(n\), a contradiction. \(\square\)

### Theorem 1. Unrestricted Type I projector supremum

Every entangled Type I rank-4 PPT projector satisfies \(\lambda_* < 1 - 1/\sqrt{2}\) strictly (with no LMM assumption). The value \(1 - 1/\sqrt{2}\) is the unattained supremum even within the strictly non-LMM Type I projector subclass.

**Proof.** Take the real source \(R\) of [3, Theorem 16(b)]. We first justify its four real columns across **any** cut, including \(B|AC\) and \(C|AB\). With the chosen qubit first write \(R = \left(\begin{smallmatrix} A & B \\ B & C \end{smallmatrix}\right)\) with real symmetric blocks. In the nonsingular case rank four forces \(C = B A^{-1} B\) by the Schur complement. Diagonalize
\[
 A^{-1/2} B A^{-1/2} = \sum_i \lambda_i [q_i],\qquad v_i = A^{1/2} q_i .
\]
Then \(R = \sum_i [(1, \lambda_i)^T] \otimes [v_i]\). This requires no assumption of a generic nonsingular block. If \(A\) has rank \(r < 4\), positivity gives \(\ker A \subseteq \ker B\) by testing a kernel vector against arbitrary second-block vectors. Apply the same calculation on \(\operatorname{ran} A\) with the pseudoinverse. Block elimination gives \(C - B A^+ B \ge 0\) of rank \(4 - r\). Its real spectral columns with first factor \((0, 1)^T\) complete the four terms.

Normalize the qubit rays \(x_i\) and absorb scales into \(u_i\). If any rays coincide there are at most three distinct real rank-one projectors. These are linearly independent since three distinct points on the Bloch circle cannot be collinear in its affine trace-one plane. By (2) the \(f(u_i)\) sum to zero in each group. Each grouped BC operator is PPT and separable, contradicting entanglement of the source. Thus all rays are distinct.

Write the product filter as \(\bigotimes S_k\), ignoring output unitaries so \(S_k = \sqrt{H_k}\), \(H_k > 0\). A matrix of four columns whose product with its adjoint is \(\alpha P\) has four equal singular values. Therefore
\[
 (x_i^T H_A x_j)\big(u_i^T (H_B \otimes H_C) u_j\big) = \alpha \delta_{ij}. \tag{3}
\]
If all \(H_k\) are real, the filtered state is still locally transpose invariant. Normalize the factors of its orthogonal columns and apply Lemma 2. In particular the BC columns are independent, since a matching with no unit overlap has positive definite Gram matrix and unit overlap would imply separability.

Otherwise name a site with nonreal \(H_k\) as A and use its cut. For \(i \ne j\),
\(\operatorname{Im}(x_i^T H_A x_j) = \operatorname{Im}(H_A)_{12} \det[x_i, x_j] \ne 0\).
Hence \(U = (u_1, \ldots, u_4)\) satisfies
\[
 U^T (H_B \otimes H_C) U = \operatorname{diag}\big(\alpha / (x_i^T H_A x_i)\big) > 0.
\]
The determinant proves invertibility of \(U\), and congruencing back proves reality of the tensor product. Taking partial traces gives real \(H_B, H_C\) since each has positive trace. Their positive square roots are real. The output retains real BC factors and \(T_B\) invariance, as required in Lemma 2. This proves strictness for non-LMM projectors. The independent fixed-\(s\) argument of Theorem 4 proves strictness in the LMM case.

For sharpness consider the solvable tilted non-LMM Type I projector family
\[
 8\rho = I + a\,IYI + b\,IXZ + u\,XXX + v\,ZZZ,\qquad a^2 + b^2 + u^2 + v^2 = 1 .
\]
The four words anticommute pairwise, and partial transposes only change signs. Thus this is a PPT projector with \(Q = b^2 / 4\) and middle bias \(a\). Its exact criterion is
\[
 t^2 \{a^2 + b^2 + (|u| + |v|)^2\} \le 1. \tag{4}
\]
Necessity is proved both analytically below and formally in Lean 4; sufficiency below is analytic. For product Bloch vectors \(A, B, C\) take the three coordinates \(B_y, B_x C_z, \epsilon A_x B_x C_x + \eta A_z B_z C_z\), with signs matching \(u, v\). The last square is at most \(B_x^2 C_x^2 + B_z^2 C_z^2\) by Cauchy-Schwarz. The sum of squares is at most one by the C and B ball constraints. Convexity gives necessity. At contact write \(a' = t a, b' = t b, k = t(|u| + |v|), L = \sqrt{1 - a'^2} = \sqrt{b'^2 + k^2}\). For \(k > 0\) use independent uniform signs \(s, w\) in two pools, in \(X, Y, Z\) order,
\[
\begin{array}{c|ccc}
 \text{relative mass} & A & B & C \\ \hline
 |u| & (\epsilon s, 0, 0) & (L w, a', 0) & (k s w / L, 0, b' w / L) \\
 |v| & (0, 0, \eta s) & (b' w, a', k s w) & (0, 0, w)
\end{array}
\]
Normalize by \(|u| + |v|\). The vectors are unit, and averaging keeps precisely the displayed terms. For \(u = v = 0\) condition on C in the Z basis. Mix with white noise for smaller visibilities. On the sphere, \(a^2 + b^2 + (|u| + |v|)^2 = 1 + 2|uv|\), so entanglement additionally requires \(u v \ne 0\). Taking \(a, b \ne 0\) tending to zero and \(u = v = \sqrt{(1 - a^2 - b^2)/2}\) proves the claimed non-LMM limit \(1 - 1/\sqrt{2}\) with \(Q > 0\). \(\square\)

**Parameter test.** For a fixed source with invertible \(U\), (3) is also a constructive test. Choose \(H_A > 0\) and a positive Hermitian matrix \(K\) with \(K_{ii} = 1/(x_i^T H_A x_i)\) and \(K_{ij} = 0\) off the possible orthogonality matching. Put \(L = U^{-T} K U^{-1}\). The test \(L = (\operatorname{Tr}_C L) \otimes (\operatorname{Tr}_B L) / \operatorname{Tr} L\) is necessary and sufficient for positive local factors on BC, with the scale absorbed in \(\alpha\). This follows by taking the partial traces and substituting back in (3).

## 3. Type II filter classification and optimization

### Theorem 2. Exhaustive normal-form families for entangled Type II rank-4 PPT projectors

Up to local unitaries and qubit permutations, every entangled Type II rank-4 PPT projector comes from the normal form
\[
 8\rho_0 = I + \sum_{j = x, y, z} c_j \sigma_j^{\otimes 3},\qquad \|c\|_2 = 1 \tag{5}
\]
with at least two nonzero \(c_j\), by one of **three exhaustive normal-form families** of local filters (writing \(H_i = S_i^\dagger S_i \propto I + h_i \cdot \sigma\) with determinant normalized to one):

1. **Case 1 (LMM three-axis family):** All \(h_i = 0\) (zero boost is counted in Case 1 only).
2. **Case 2 (Single-site boost on an absent axis):** Exactly one site has nonzero \(h_i\) along a missing axis \(j\) with \(c_j = 0\).
3. **Case 3 (Symmetric three-site boost along an occupied axis):** For \(0 < |c_j| < 1\), the three boost vectors lie on axis \(j\) with signed components \((-b e c_j, b|c_j|, e|c_j|)\), \(b, e = \pm 1\).

Each family contains continuous local-unitary invariants (for instance, in Case 1 the flattening singular values of the triple correlator are the unordered \(|c_j|\)), so these three normal-form families comprise infinitely many local-unitary orbits. For labelled sites, Case 2 includes each choice of the boosted site.

After axis relabelling, every state in Cases 1, 2, and 3 is a three-qubit X-state with equal anti-diagonal magnitudes. Their exact full-separability criteria below are specializations of the three-qubit X-state separability theorem of Han and Kye [4, Theorem 4.1] and Chen, Han, and Kye [5, Theorem 3.2, eq. (21)]. The new content here is (a) the exhaustion of all local filters that preserve the rank-4 projector condition and (b) the exact optimization over the resulting non-LMM projector families.

The overall Type II projector maximum is \(1 - 1/\sqrt{3}\), attained in Case 1 at \(|c_x| = |c_y| = |c_z| = 1/\sqrt{3}\) (known from Cianciaruso, Bromley, and Adesso [13]). The maximum over all non-LMM Type II projectors is attained in Case 3 at \(0.34897411054013900669432628960942317744318487907599\) (rounded to 50 decimal places). In particular, the **maximum** over non-LMM Type II projectors strictly exceeds the Type I projector supremum \(1 - 1/\sqrt{2}\) (though individual non-LMM Type II states, such as Case 2 examples, can lie below \(1 - 1/\sqrt{2}\)).

**Specialization of Han-Kye (2016) and Chen-Han-Kye (2017).** For a three-qubit X-state with computational diagonals \(a = (a_1, a_2, a_3, a_4)\), \(b = (b_1, b_2, b_3, b_4)\) (paired anti-diagonally as \((000,111), (001,110), (010,101), (011,100)\)) and anti-diagonals of common magnitude \(r\) and phase difference \(\phi\), Han and Kye [4, Theorem 4.1] and Chen, Han, and Kye [5, Theorem 3.2, eq. (21)] proved that the state is fully separable if and only if
\[
 \Delta \ge r \sqrt{1 + |\sin(\phi / 2)|},
 \qquad
 \Delta = \min\big\{\sqrt{a_i b_i},\ (a_1 b_2 b_3 a_4)^{1/4},\ (b_1 a_2 a_3 b_4)^{1/4}\big\}. \tag{CHK}
\]
For the transverse operator \(u XXX + v YYY\), the four anti-diagonals in the Z-basis are \(u + i v, u - i v, u - i v, u + i v\), giving common magnitude \(r = \sqrt{u^2 + v^2}\) and \(r^2 |\sin(\phi/2)| = 2|uv|\), so the right-hand side of (CHK) simplifies identically to \(|u| + |v|\):
- **Case 1:** The Z-basis diagonals are \(1 \pm t c_z\), so \(\Delta = 1 - t|c_z|\), yielding \(t(|c_x| + |c_y| + |c_z|) \le 1\) (the octahedron of [13] and [4, 5]).
- **Case 2:** Relabelling the boosted axis to Z, the diagonals give \(\Delta = \sqrt{1 - t^2 a^2}\), yielding \(t^2 [a^2 + (|u| + |v|)^2] \le 1\).
- **Case 3:** With \(a \ge 0\) after local alignment (or \(y = 2 t |a|\) for signed \(a\)), the Z-basis diagonals on even-parity indices are \(1 + y\) once and \(1 - y\) three times, so the smaller fourth-root product gives \(\Delta = [(1 + y)(1 - y)^3]^{1/4}\), yielding \(H^4 \le (1 + y)(1 - y)^3\) where \(H = t(|u| + |v|)\).
- **Common-axis boosts (Section 6):** Filtering (5) along a single principal axis also produces an X-state with equal anti-diagonal magnitudes, so its exact separability threshold is computable from (CHK) as well.

Below we give the complete projector-preserving filter exhaustion and self-contained algebraic derivations of each criterion (whose filter-conjugation step mirrors Lemma 2.5 of Chen, Han, and Kye [5]), followed by the optimization over Case 3.

**Reduction to equal weights.** In Proposition 17 of [3] (compare Theorem 20 of [2]), write the Bell blocks as \(M_s \otimes [\Phi_s]\), with rank-one positive \(M_s\) and Bell signs \(s_x s_y s_z = -1\) for \(XX, YY, ZZ\). The sum \(R_A = \sum M_s\) is invertible, since a pure marginal would leave a PPT two-qubit factor. The filter \(S_A = R_A^{-1/2}\) (up to scalar for determinant one) gives \(\sum M'_s = I_2\). Each Bell projector transposed on B equals \(I_4/2\) minus a permuted Bell projector, so PPT gives \(M'_s \le I_2/2\). Their traces sum to two, forcing all four to be \(1/2\). Hence \(M'_s = (I + n_s \cdot \sigma)/4\) with unit \(n_s\) summing to zero. Normalize the total trace by two.

Expanding the Bell projectors gives A coefficient vectors \(v_j = \sum_s s_j n_s / 4\). Each is a signed half sum of two directions. Opposite pair dot products agree by squaring the zero-sum relation, so the three \(v_j\) are orthogonal. Orthogonality of the four sign columns including the constant gives \(\sum_j |v_j|^2 = 1\). A proper rotation on A gives (5) with signed coefficients, including zero axes. No reflection of a qubit frame is needed.

**Exhaustion of projector-preserving filters.** The source columns of \(4\rho_0\) are \(x_s \otimes \Phi_s\), with qubit Bloch directions \(n_s = (s_j c_j)_j\), distinct when at least two axes occur. By (3) with adjoints the off-diagonals of \(H_B \otimes H_C\) in the Bell basis are supported on a matching. Every nonempty matching is contained in the two pairs with common \(s_j\) for some \(j\). This block structure passes by functional calculus to
\[
 \log(H_B \otimes H_C) = (\log H_B) \otimes I + I \otimes (\log H_C).
\]
On an edge of common \(s_k\), \(\sigma_k \otimes I\) exchanges the endpoints up to phase and \(I \otimes \sigma_k\) acts by \(s_k\) times that exchange. The two amplitudes for \(k \ne j\) therefore kill both sum and difference of the two \(k\)-components. If no edges occur, \(H_B = H_C = I\) and equal diagonal compression requires \(h_A \perp n_s\) for all \(s\), giving Case 1 (zero boost) or Case 2 (nonzero boost on a missing axis).

Otherwise \(H_B, H_C\) are \(\exp(v \sigma_j), \exp(w \sigma_j)\). On the edge \(s_j = \ell\) the diagonal entries are \(\cosh(v + \ell w)\), with off-diagonal magnitude \(|\sinh(v + \ell w)|\). On any active edge the two filtered A rays are orthogonal and have equal norm. For the invertible matrix \(X_0\) of those two unit source rays, \(X_0^\dagger H_A X_0 \propto I\), so \(H_A \propto (X_0 X_0^\dagger)^{-1}\). Since \(X_0 X_0^\dagger = I + \ell c_j \sigma_j\), this forces \(h_A = -\ell c_j e_j\), including antipodal pairs.

Two active edges force \(c_j = 0, h_A = 0\) and \(\cosh(v + w) = \cosh(v - w)\), hence \(v w = 0\) (reducing to Case 2 on B or C, or Case 1 if both vanish). One active edge forces \(v = \ell w\) and
\[
 (1 - c_j^2)\cosh(2v) = 1 + c_j^2,\qquad |\tanh v| = |c_j|.
\]
These are precisely the signs in Case 3. Each step reverses to give scalar compression. For completeness a single occupied axis in (5) is separable. Its parity basis has equal compressed diagonals only if both diagonal entries of each \(H_i\) agree, by taking logarithms on the four signs. Pairs differ at two sites, so at most one factor has off-diagonals; this permits one boost perpendicular to that axis and preserves separability. Separable states outside the entangled classification likewise have zero threshold.

**Case 1.** By (CHK) (and also directly via product Cauchy-Schwarz and signed parity pools, formalized both directions in Lean 4), the exact condition is \(t L \le 1,\ L = \sum_j |c_j|\). On products \(\sum_j |A_j B_j C_j| \le |A||B|\|C\|_\infty \le 1\), giving a signed witness. Conversely use masses \(t|c_j|\) on the uniform four eigenstate triples of axis \(j\) and parity \(\operatorname{sgn} c_j\), skipping zero coefficients, and fill \(1 - t L\) with white noise. All weights are nonnegative even for negative \(c_j\), recovering the octahedron of [13] and [4, 5]. Since \(L \le \sqrt{3}\), \(t_* \ge 1/\sqrt{3}\) with equality precisely for equal magnitudes. We also provide an exact \(\mathbb{Q}(\sqrt{3})[i]\) `Sym^2(A)` dual certificate for the equal-axis optimum in `data/endpoint.json` (while noting that \(I - XXX - YYY - ZZZ\) already provides a simpler exact product witness).

**Case 2.** Align the missing axis with Y (for a nonzero boost \(a \ne 0\)). Direct congruence gives
\(8\rho = I + a YII + u XXX + v ZZZ,\ a^2 + u^2 + v^2 = 1\).
By (CHK) after axis relabelling (and verified directly below; necessity is formalized in Lean 4 while sufficiency is analytic), the exact condition is \(t^2 [a^2 + (|u| + |v|)^2] \le 1\). Indeed the signed triple sum on a product has magnitude at most \(\sqrt{A_x^2 + A_z^2}\), hence lies in the unit disk together with \(A_y\). Conversely mix axes X and Z in proportions \(|u|, |v|\), choosing independent B, C eigenvalue signs and giving A height \(t a\) on Y and the chosen transverse component \(t(|u| + |v|)\) times their product and the coefficient sign. Zero transverse sum needs only the biased A state. Since \(a^2 + (|u| + |v|)^2 \le 2 - a^2\), the noise satisfies \(\lambda_* < 1 - 1/\sqrt{2}\) strictly for every nonzero boost \(a \ne 0\) (approaching \(1 - 1/\sqrt{2}\) only at the \(a = 0\) Case 1 planar LMM limit).

**Case 3.** Align the boost axis with Z and choose proper local rotations so all local biases are nonnegative (\(a \ge 0\); for signed \(a\), replace \(y = 2 t a\) by \(y = 2 t |a|\) below). If \(r = |c_j| \in (0, 1)\), the input longitudinal coefficient in these frames is \(-r\). Up to scalar each local congruence maps \(I, Z\) to \(I + r Z, Z + r I\) and \(X, Y\) to \(\sqrt{1 - r^2}\) times themselves. Expanding the longitudinal terms cancels all pairs and leaves identity coefficient \(1 - r^4\). Thus
\[
 8\rho = I + a D + u XXX + v YYY,\quad D = ZII + IZI + IIZ - ZZZ,\quad
 a = \frac{r}{1 + r^2} \in (0, 1/2),\quad 4 a^2 + u^2 + v^2 = 1. \tag{6}
\]
The transverse magnitudes are the other \(|c_i|\) times \(\sqrt{1 - r^2}/(1 + r^2)\). Conversely \(r \mapsto a\) increases from zero to \(1/2\), and the transverse circle is covered. Directly \(D^2 = 4 I\) and the three terms anticommute, so every indicated choice is a PPT projector, including the limiting cases \(a = 0\) (Case 1 planar) and \(a = 1/2\) (diagonal separable). The spin formula gives \(Q = 0\).

With \(a \ge 0\), \(y = 2 t a\), and \(H = t(|u| + |v|)\), specializing (CHK) gives full separability equivalent to
\[
 \boxed{H^4 \le R(y) = (1 + y)(1 - y)^3.} \tag{7}
\]
Self-contained proof (matching Lemma 2.5 of [5] for sufficiency; formalized in Lean 4 for necessity on \(0 \le y \le 1\) and constructively for sufficiency on \(y < 1\) given a fourth root \(k\)): for a product with longitudinal coordinates \(z_i\), Holder's inequality on the two transverse components, followed by \(\|\cdot\|_3 \le \|\cdot\|_2\), bounds the absolute triple sum by \(\prod_i \sqrt{1 - z_i^2}\). This equals the geometric mean of \(\prod_i (1 + s_i z_i)\) over the four even-parity sign triples \(\prod s_i = 1\). By the triangle inequality and concavity of the geometric mean, for mixtures we may use their averaged diagonals. In units of \(8\rho(t)\) these are
\(d_s = 1 + (y/2)(\sum_i s_i - \prod_i s_i)\), giving \(1 + y\) once and \(1 - y\) three times on those signs. This proves necessity.

For \(y < 1\) set \(k = ((1 + y)/(1 - y))^{1/4} \ge 1\) and \(M = \operatorname{diag}(k, 1/k)\). Use the X and Y parity sums from Case 1 with coefficients \(t|u|, t|v|\), conjugated on each site by \(\sqrt{M}\). In the unnormalized convention this maps \(I\) to \(M\) and leaves X, Y fixed. These positive product sums supply the transverse terms at diagonal cost \(H k^{\sum_i s_i}\). Inequality (7) gives \(H k^3 \le 1 + y,\ H/k \le 1 - y\). The other costs \(H k, H/k^3\) obey the same respective bounds. The remaining diagonal is nonnegative and separable. Normalize individual product terms by their traces, whose sum after division by eight is one. At \(y = 1\) the criterion forces \(H = 0\), and the matrix is diagonal.

**Optimization.** For fixed \(a \in [0, 1/2]\), the largest noise occurs at \(|u| = |v| = \sqrt{(1 - 4a^2)/2}\) by Cauchy-Schwarz and monotonicity in \(H\). The contact equation is
\[
 t^2 = f(y) = y^2 + \tfrac{1}{2}\sqrt{R(y)},\qquad a = y / (2 t).
\]
It covers \(0 \le a \le 1/2\) once, since \(R(y)/y^4\) decreases strictly on \((0, 1)\). In the interior, \(f'(y) = 0\) is
\(4 y \sqrt{R(y)} = (1 + 2 y)(1 - y)^2\). Both sides are positive. The difference of squares factors as \((1 - y)^3 p(y)\) with
\[
 p(y) = 20 y^3 + 16 y^2 - 3 y - 1.
\]
The quotient \(p(y)/y\) increases strictly, with opposite signs at \(0.29, 0.30\). Thus \(f'\) changes from negative to positive exactly once and the endpoints cannot minimize. Let \(y_*\) be that unique positive root. Then \(t_{\min} = \sqrt{f(y_*)}\), \(a_* = y_* / (2 t_{\min})\). Rigorous interval arithmetic (verified at 100+ digits; absolute error below \(5 \times 10^{-51}\)) gives the following 50-decimal-place rounded values:

| Quantity | Rounded value (50 decimal places) |
|---|---|
| \(y_*\) | `0.29320295729974034089948858969619754161089685061575` |
| \(1 - t_{\min}\) | `0.34897411054013900669432628960942317744318487907599` |
| \(a_*\) | `0.22518532830007966349830586228139457155761123263803` |
| \(\lvert u_*\rvert = \lvert v_*\rvert\) | `0.63133440888072200972155045328440705697127029811241` |
| \(1 - \sqrt{5793313}/3697\) | `0.34895044561511222624821416469020004041976176441852` |

This maximum lies strictly between the Type I supremum \(1 - 1/\sqrt{2}\) and the three-axis LMM Type II maximum \(1 - 1/\sqrt{3}\), completing Theorem 2. \(\square\)

## 4. A strict symmetric-extension gap on the white-noise ray

### Theorem 3. Exact rational symmetric extension for an entangled full-rank noisy state on the white-noise ray

In (6) let
\[
 d = 5793313,\qquad 8\rho = I + \frac{1105 D + 3024 (XXX + YYY)}{2\sqrt{d}},
 \qquad t_0 = \frac{\sqrt{d}}{3697}.
\]
Then \(\rho\) is a permutation-symmetric rank-4 PPT projector with exact separability contact \(t_* = t_0\). However, the **full-rank noisy mixture** \(\rho(t_1) = t_1 \rho + (1 - t_1) I_8 / 8\) on the white-noise ray of \(\rho\) at \(t_1 = (1001/1000) t_0\) is strictly entangled yet admits an exact rational \(\mathbb{Q}[i]\) PPT extension supported on the Bose-symmetric subspace \(\operatorname{Sym}^2(A) \otimes B \otimes C\) of two copies of any one chosen site. (Note that this extendible entangled state is the full-rank noisy mixture \(\rho(t_1)\) on the white-noise ray, NOT the bare rank-4 projector \(\rho\) itself.) These are three separate single-site extensions; their intersection underestimates the required white noise by at least \(t_0 / 1000\).

**Proof.** Here \(1105^2 + 3024^2 / 2 = d\). At contact \(y_0 = 1105/3697,\ H_0 = 3024/3697,\ k = 7/6\) and \(H_0^4 = R(y_0)\). Increasing the visibility strictly increases \(H\) and decreases \(R\). At \(t_1 = (1001/1000) t_0\), the exact quartic violation is
\[
 H_1^4 - (1 + y_1)(1 - y_1)^3
 = \frac{114330580074194179233}{50529889873000000000000} > 0
\]
(also kernel-verified in Lean 4 as `case3_k76_entangled_at_1001`).

The square roots cancel identically in \(T = \rho(t_1)\), giving entries in \(\mathbb{Q}[i]\). Partition \(T = (T_{ab})_{a, b = 0, 1}\) into \(4 \times 4\) BC blocks. The following three exact rational blocks (matching `data/extension.json` entrywise) define the entire certificate:
\[
 D_0 = 10^{-9}\operatorname{diag}(70510699,\ 49413276,\ 49413276,\ 38035757),
\]
\[
 U = 10^{-9}(29505092)(X \otimes X - i\, Y \otimes Y),
 \qquad V = 0.
\]
Explicitly, \(U\) is antidiagonal with entries \(10^{-9}(29505092)(1 + i,\ 1 - i,\ 1 - i,\ 1 + i)\) along positions \((0,3), (1,2), (2,1), (3,0)\). (Using a uniform-phase \((1 + i) J_4\) block instead produces an indefinite matrix with a negative \(2 \times 2\) principal minor on indices \((5, 14)\), confirmed as a negative control in `verification/verify_all.py`.)

Set \(L = T_{01} - U\) and form
\[
 B = \begin{pmatrix}
 T_{00} - D_0 & U & V \\
 U^\dagger & D_0 & L \\
 V^\dagger & L^\dagger & T_{11} - D_0
 \end{pmatrix},\qquad
 M_{a_1 a_2 b c,\ a'_1 a'_2 b' c'} =
 (B_{a_1 + a_2,\ a'_1 + a'_2})_{b c,\ b' c'} .
\]
The indices of \(B\) start at zero. Equal rows and columns for \(01\) and \(10\) annihilate the antisymmetric singlet subspace (stronger than mere commutation with \(\operatorname{SWAP}_{A_1, A_2}\)). Tracing out the second copy sums adjacent diagonal blocks or \(U + L = T_{01}\), giving exact marginal \(\operatorname{Tr}_{A_2}(M) = T\) and unit trace.

For exact reproducibility, transpose any subset of qubits in order \(A_1, A_2, B, C\) and run pivoted Sylvester congruence elimination over \(\mathbb{Q}[i]\): reject any negative diagonal pivot; at zero require the entire active row and column to vanish and delete it; at positive pivot \(p\) update the trailing Schur complement \(N \mapsto N - v v^\dagger / p\). Every one of the 16 partial transposes is exact PSD with zero rejected pivots and the following exact ranks across the 8 inequivalent cuts (complements follow by full transpose and are also verified independently in `verification/verify_all.py`):

| Transposed sites | none | \(A_1\) | \(A_2\) | B | C | \(A_1 A_2\) | \(A_1 B\) | \(A_1 C\) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Exact PSD rank | 12 | 16 | 16 | 12 | 12 | 12 | 16 | 16 |

Because \(T\) is permutation-invariant across \(A, B, C\), relabelling yields three separate single-site two-copy symmetric PPT extensions on \(\operatorname{Sym}^2(A)\), \(\operatorname{Sym}^2(B)\), and \(\operatorname{Sym}^2(C)\). Mixing with the white-noise extension supplies feasible extensions on the entire segment \([0, t_1]\), whereas (7) fails strictly above \(t_0\). \(\square\)

## 5. The six-dimensional section and fixed invariant

### Theorem 4. Exact section LMI and sharp LMM classification

Use \(P(g) = g_1 Z + g_2 X,\ U = ZZ + XX,\ V = XZ - ZX,\ L = ZZ - XX,\ D = XZ + ZX\) in this section. For real \(b, d\) and \(g, h \in \mathbb{R}^2\), set
\[
 8\rho = I + \tfrac{1}{2}[I \otimes (b V + d D) + P(g) \otimes U + P(h) \otimes L],
 \qquad K = \begin{pmatrix} b & 0 \\ 0 & d \\ g & J h \end{pmatrix},\quad J(h_1, h_2) = (h_2, -h_1).
\]
Full separability is equivalent to \(\|K\|_{\mathrm{op}} \le 1\), or
\[
 \begin{pmatrix} I_4 & K \\ K^T & I_2 \end{pmatrix} \succeq 0. \tag{8}
\]
This also describes the projection of the entire separable set onto these six expectations. Throughout the section \(\lambda_* = \max(0, 1 - 1/\|K\|_{\mathrm{op}})\) for physical states, interpreted as zero at \(K = 0\). On the rank-4 boundary,
\[
 \lambda_* = 1 - (1 + |\det[g, h]|)^{-1/2}.
\]
Over **all** LMM Type I projectors at fixed \(s = 4Q \in (0, 1]\), the sharp maximum is \(1 - t(s)\) with unique positive root
\[
 (2 - s) t^2 + 2(s / 3)^{3/2} t^3 = 1. \tag{9}
\]
The Type II LMM class is Case 1 of Theorem 2.

**Physicality.** All local transposes fix the section. On BC the two Pauli pairs \((U/2, V/2), (L/2, D/2)\) square within each pair to the respective projectors \((I \pm (ZZ)(XX))/2\), anticommute there and have zero cross products. Each member is traceless and supported on its sector. Thus the deviation \(8\rho - I\) is traceless on each four-dimensional sector and squares there to \(r_1 I, r_2 I\), respectively, with \(r_1 = b^2 + |g|^2,\ r_2 = d^2 + |h|^2\). The spectrum is \((1 \pm \sqrt{r_i})/8\) twice per sign, coalescing to multiplicity four at zero radius. Positivity means \(r_i \le 1\) for both, and rank four requires both equal to one, giving a projector state. The spin formula gives
\[
 Q = (2 + b^2 + d^2 - |g|^2 - |h|^2)/16,
 \qquad Q_{\mathrm{boundary}} = (b^2 + d^2)/8 .
\]
On this boundary \(K^T K\) has unit diagonal and off-diagonal \(\det[g, h]\), giving the claimed formula by noise scaling once (8) is proved.

**Necessity.** The expectations of \(I V, I D, (Z U, X U), (Z L, X L)\) are \(b, d, g, h\) by Pauli orthogonality. For a complex product let \(a, B, C\) be the three Bloch projections onto the ordered \(Z, X\) disk. Put
\[
 u = B_z C_z + B_x C_x,\quad v = B_x C_z - B_z C_x,\quad
 w = B_z C_z - B_x C_x,\quad r = B_x C_z + B_z C_x.
\]
The observed tuple is \((v, r, u a, w a)\), so the two columns are orthogonal and their squared lengths are bounded by \(u^2 + v^2 = w^2 + r^2 = |B|^2 |C|^2 \le 1\). Convex mixtures give contractions by the triangle inequality. The Schur complement of \(I_4\) gives (8).

**Sufficiency.** Set \(p_0 = \sqrt{1 - b^2}, q_0 = \sqrt{1 - d^2}\), \(x = g / p_0,\ y = h / q_0\). If \(|b| = 1\) then \(g = 0\) by the first column bound and set \(x = 0\); likewise for \(|d| = 1\) use \(h = y = 0\). For nonzero denominators the principal minors of \(I - K^T K\) are equivalent to
\[
 |x|, |y| \le 1,\quad 1 - |x|^2 - |y|^2 + (x \cdot y)^2 \ge 0
 \iff |x + y| + |x - y| \le 2
\]
where the equivalence uses the norm bounds on the left. Indeed the triangle condition implies both bounds, and after one squaring the remaining comparison is \(|x + y||x - y| \le 2 - |x|^2 - |y|^2\) with nonnegative right side; squaring again gives the determinant condition. The zero-denominator choices satisfy the triangle condition directly.

Take \(s_+ = |x + y|/2,\ s_- = 1 - s_+\), so \(2 s_\delta \ge |x + \delta y|\). For each positive mass \(s_\delta\) draw a uniform sign \(i\) and set
\[
 u = i p_0,\quad v = b,\quad w = i \delta q_0,\quad r = d,\quad
 a = i (x + \delta y)/(2 s_\delta),\qquad
 T = \tfrac{1}{2}\begin{pmatrix} u + w & r - v \\ r + v & u - w \end{pmatrix}.
\]
The A vector lies in the disk. Both circle identities give \(\det T = 0,\ \|T\|_F = 1\). Normalize a nonzero row to obtain \(C\), and take \(B = T C\). Then \(T = B C^T\) and both vectors are unit. Average \((B, C)\) and \((-B, -C)\) equally; this cancels all terms containing just one of B, C. Averaging \(i\) kills the A marginal, mean \(u, w\), and the A correlations with \(v, r\). The remaining \(\mathbb{E}(a u), \mathbb{E}(a w)\) are \(g, h\), since \(s_\delta = 0\) forces \(x + \delta y = 0\). This reconstructs all entries. Each product has mass \(s_\delta / 4\) before splitting a mixed A vector into two pure states, giving at most 16 pure products (or at most 8 when the triangle condition is tight).

**Dual and real moment extension.** For an entangled section input set \(t = 1 / \|K\|_{\mathrm{op}} < 1\) and
\[
 (B_0, D_0, G, H) = t(b, d, g, h),\quad l = 1 - B_0^2,\quad r_0 = 1 - D_0^2,\quad
 j_0 = G \cdot H,\quad \Delta = l r_0 - j_0^2 .
\]
Here \(l - |G|^2, r_0 - |H|^2 \ge 1 - t^2 > 0\), so Cauchy-Schwarz gives \(\Delta > 0\). Let
\(\alpha = (r_0 G - j_0 H)/\Delta,\ \beta = (l H - j_0 G)/\Delta\).
Saturation gives \(l r_0 - r_0 |G|^2 - l |H|^2 + j_0^2 = 0\). Multiplying this expression by \(j_0\) gives \(\Delta^2 \alpha \cdot \beta\). Define
\[
 W = w_0 I - 2[P(\alpha) U + P(\beta) L + |\alpha|^2 B_0 I V + |\beta|^2 D_0 I D],
 \quad w_0 = 1 + |\alpha|^2 (1 + B_0^2) + |\beta|^2 (1 + D_0^2).
\]
On any complex product its expectation is
\[
 |a - \alpha u - \beta w|^2 + |\alpha|^2 (v - B_0)^2 + |\beta|^2 (r - D_0)^2
 + 1 - |a|^2 + |\alpha|^2 (1 - u^2 - v^2) + |\beta|^2 (1 - w^2 - r^2) \ge 0 .
\]
The definitions give \(G = l \alpha + j_0 \beta,\ H = j_0 \alpha + r_0 \beta\) and saturation gives \(\alpha \cdot G + \beta \cdot H = 1\). Thus \(\operatorname{Tr} W \rho(t) = 0\), \(\operatorname{Tr} W I/8 = w_0 > 0\), and \(t \operatorname{Tr} W \rho = -(1 - t) w_0 < 0\).

There is a corresponding exact **real** moment test. Independent local transpose averaging of a separable transpose-invariant matrix makes all local factors real; split them into real pure factors. For real amplitude pairs let \(y_i\), \(i \in \{0, \ldots, 4\}^3\), denote moments of homogeneous degree four per site indexed by the powers of the second coordinates. Require
\[
 (y_{i + j})_{i, j \in \{0, 1, 2\}^3} \succeq 0,\qquad
 \sum_{k \in \{0, 1\}^3} y_{a + c + 2k} = \rho(t)_{ac}\quad (a, c \in \{0, 1\}^3).
\]
Products give feasible moments. On real pure circles the three slack terms in the witness vanish. Multiplying each linear feature \(1, a_z, a_x, u, v, w, r\) by the product of the three squared local amplitude norms gives a polynomial of degree two per site. Squaring the homogenized expressions gives \(\langle \psi | W | \psi \rangle \|\psi\|^2\) for the unnormalized product \(\psi\). Applying the moment functional is nonnegative by the \(27 \times 27\) matrix and equals \(\operatorname{Tr} W \rho(t)\) by the marginal constraints. This proves exactness on the section for this real test, distinct from the single-site extensions of Theorem 3.

**Normal forms for LMM states.** For a sum \(H\) of traceless single-site Hermitians, \(f(s) = \operatorname{Tr}(\rho e^{s H})\) is convex and \(f'(0) = 0\) for LMM \(\rho\). Polar decomposition therefore makes \(\rho\) trace minimizing under determinant-one product filters. If two normalized LMM states are filter equivalent, applying this minimum in both directions forces equality. Spectral expansion then gives \(H \rho = 0\), hence \(H^k \rho = 0\) for all positive \(k\) and \(e^{H/2} \rho e^{H/2} = \rho\). Only the local unitary factor changes the state. This gives Case 1 for LMM Type II.

For entangled LMM Type I, let \(S\) send the real source \(R\) of [3] to a positive multiple of \(\rho\). For any competitor \(T\), the factorization \(T = (T S^{-1}) S\) proves that \(S\) minimizes the filtered trace of \(R\). Local transpose invariance makes this trace depend only on \(R_i = \operatorname{Re}(S_i^\dagger S_i) > 0\), by averaging each factor with its transpose. But \(\det R_i = 1 + (\operatorname{Im}(S_i^\dagger S_i)_{12})^2\). Replacing these matrices by \(R_i / \sqrt{\det R_i}\) and filtering with their real positive square roots would strictly lower the trace if any determinant exceeded one. Thus all positive polar factors are real. A real \(A\) satisfies \((A M A^T)^T = A M^T A^T\), so local transpose invariance persists. In these bases only \(I, X, Z\) occur. Already separable projectors require no orbit hypothesis.

**A pair matrix of rank two.** Pair matrices are the coefficient arrays of the weight-two words on each pair. Set \(F = 8\rho - I,\ F^2 = I\). Permute to place the rank-two pair on BC and perform a real singular value decomposition. Every \(O(2)\) frame change in the \(Z, X\) plane is realized by a qubit Y rotation and, if necessary, conjugation by Z. Thus
\[
 F = I M + X N + Z R,\qquad M = a ZZ + b' XX,\quad a b' \ne 0 .
\]
Comparing A coefficients gives \(\{M, N\} = \{M, R\} = 0,\ [N, R] = 0\). Both N and R commute with \(M^2 = (a^2 + b'^2) I + 2 a b' (ZZ)(XX)\). A single B or C Pauli anticommutes with the last product and a two-site plane word commutes. Thus only BC words remain, since scalar terms would give A bias. In each of the two sectors N and R are traceless real symmetric commuting matrices, hence their coefficient vectors are parallel and perpendicular to M. Even if \(a + b' = 0\) or \(a - b' = 0\), commutation still supplies the common direction in the zero sector. If N and R both vanish take any direction perpendicular to M. B, C rotations act by the difference and sum of their plane angles on these sectors, so the rotations can be prescribed independently. Aligning the directions gives exactly the section above. Consequently
\[
 |\det[g, h]| \le \sqrt{(1 - b^2)(1 - d^2)} \le 1 - (b^2 + d^2)/2 = 1 - s .
\]
The section envelope \(1 - 1/\sqrt{2 - s}\) is sharp at \(|b| = |d|\) with orthogonal \(g, h\) of the required lengths. Equal absolute biases reduce the pair rank to at most one, so equality is excluded on the strictly rank-two stratum.

**All pair matrices of rank at most one.** If no pairs occur then \(s = 0\), excluded in Type I. For a nonzero AB pair choose axes making it a multiple of \(XXI\). Expanding in the third qubit as above forces its X and Z coefficient matrices to anticommute with \(XX\). In this anticommutator the AC and BC terms land in distinct one-site spaces, and triples contribute only scalar or YY terms. Thus incident nonzero pair directions are perpendicular at their common site. Choose simultaneous axes for the possible pairs \(XXI, ZIX, IZZ\). A triple must differ on exactly one of the two occupied sites of each present pair. There is no cancellation between distinct commuting triples, as multiplying by the given pair is injective on words. The eight support patterns give:

| Present pairs | Allowed triples before any remaining rotations |
|---|---|
| none | all eight X, Z words |
| AB | XZX, XZZ, ZXX, ZXZ |
| AC | XXX, XZX, ZXZ, ZZZ |
| BC | XXZ, XZX, ZXZ, ZZX |
| AB, AC | ZXZ, XZX |
| AB, BC | ZXZ, XZX |
| AC, BC | ZXZ, XZX |
| AB, AC, BC | ZXZ, XZX |

For a single pair relabel it AB. The triples are \(XZ P(v) + ZX P(w)\). Their square contributes \(2(v \cdot w) YYI\) in addition to a scalar, forcing \(v \perp w\). Rotate C to the canonical two words, extending a zero direction arbitrarily. This proves reduction to
\[
 F = A\,XXI + B\,ZIX + C\,IZZ + U'\,ZXZ + V'\,XZX .
\]
The five words pairwise anticommute, so \(A^2 + B^2 + C^2 = s,\ (U')^2 + (V')^2 = 1 - s\). McBee [6, Theorem 1] in these coordinates gives the exact criterion
\[
 t^2 + 2|t^2 U' V' - t^3 A B C| \le 1 . \tag{10}
\]
The sign convention agrees with the product identity \((A_x B_x)(A_z C_x)(B_z C_z) = (A_z B_x C_z)(A_x B_z C_x)\). By AM-GM the left side is at most \((2 - s) t^2 + 2(s / 3)^{3/2} t^3\). Equal positive pair coefficients \(\sqrt{s / 3}\) and opposite triples \(\pm \sqrt{(1 - s)/2}\) attain the bound for every \(t\). These are LMM PPT projectors by anticommutation and transpose invariance. The bound increases strictly for positive \(t\), exceeds one at \(t = 1\) even for \(s = 1\), and at \(1/\sqrt{2}\) is strictly below one since \(s^3 / 54 < s^2 / 4\). Its unique positive contact is smaller than \(1/\sqrt{2 - s}\) for \(s > 0\). This proves (9) across both strata. Continuity as \(s \downarrow 0\) gives the unattained limit \(1 - 1/\sqrt{2}\), completing Theorems 4 and 1. \(\square\)

![Type I fixed-invariant envelopes and the projector hierarchy](../figures/fig1_rank4_ppt_landscape.png)

**Figure 1.** Left, the Type I envelope (9), the narrower 6D section, and exact probes. The horizontal Qian-Zhang numerical reference has no assigned invariant. Right, thresholds and upper limits by projector class. Open circles mark unattained limiting values (`< 1 - 1/sqrt(2)`); filled circles mark attained values. For Shifts UPB each site contains two orthonormal bases, hence the complement is LMM with \(Q = 3/16\), \(s = 3/4\), and known threshold \(3 - 2\sqrt{2}\) agreeing with (9). The section crossing \((4, 0, 1, 1)\) uses \(b = 8/17, d = 0, g = (15/17, 0), h = (0, 1)\), hence \(Q = 8/289,\ t_* = \sqrt{34}/8\). The tilted point has \(Q = 81/868,\ t_* = \sqrt{217}/17\). The near-planar probe has \(Q = 11520000/33177634560001,\ t_* = \sqrt{66355269120002}/11520002\).

![Exact Case 3 curve and two-copy extension gap](../figures/fig2_nonlmm_case3_and_dps_gap.png)

**Figure 2.** Equal transverse magnitudes in (6). The solid curve follows the exact X-state criterion (7). The dashed curve is a numerical estimate of the single-site Bose-symmetric PPT relaxation, identical for A, B, and C by symmetry. Its noise threshold is a lower bound on the required noise, reversing order on the visibility axis. Equality occurs at the endpoints. The marked diamond is an exact rational \(\mathbb{Q}[i]\) extension for the full-rank noisy state \(\rho(t_1)\) at \(k = 7/6\), proving strictness independently of solver precision.

## 6. Bounds for two unequal-spectrum Type II filter subclasses

### Theorem 5. Two unrestricted-strength filter subclasses for Type II

For (5) filtered by any three boosts along one common principal axis, the noise threshold cannot increase and decreases strictly for any nonidentity boost tuple on an entangled source (so \(\lambda_* \le \lambda_*(\rho_0) \le 1 - 1/\sqrt{3}\)). For a single arbitrary invertible complex filter on one site, the noise threshold satisfies \(\lambda_* \le 1 - 1/\sqrt{3}\). No hypothesis on the output spectrum is required in either subclass.

(These two subclasses do not settle arbitrary unequal-spectrum Type I states or multi-site non-collinearly filtered Type II states, which remain open.)

**Common principal axis, finite AM-GM proof.** Note that any common-axis boost of (5) remains a three-qubit X-state with equal anti-diagonal magnitudes, so its exact threshold is also computable via Chen, Han, and Kye [5, eq. (21)]; the finite AM-GM proof below establishes the uniform monotonicity inequality \(\lambda_*(S \rho_0 S^\dagger) \le \lambda_*(\rho_0)\) directly. Choose Z as the common axis. Write \(H_i = S_i^\dagger S_i\), \(H_i^{-1} = \operatorname{diag}(x_i, 1/x_i)\), \(x_i > 0\), and \(X_s = \prod_i x_i^{s_i}\). Let
\[
 L = \|c\|_1 \ge \|c\|_2 = 1,\qquad
 Z_0 = \operatorname{Tr}\left(\rho_0 \bigotimes_i H_i\right)
     = \tfrac{1}{8} \sum_s (1 + c_z \prod_i s_i) / X_s \ge 1 .
\]
Indeed \(\prod X_s = 1\) within each parity class of four signs, so both arithmetic means of their reciprocals are at least one. In the entangled sector \(|c_z| < 1\) both classes have positive weight and equality forces every \(X_s = 1\), hence every \(x_i = 1\).

Pulling back the noisy filtered state at \(t > 0\) and multiplying by \(8 Z_0 / t\) gives
\[
 I + \sum c_j \sigma_j^{\otimes 3} + \beta \bigotimes_i H_i^{-1},
 \qquad \beta = Z_0 (1 - t) / t .
\]
At \(1/L\), \(\beta = (L - 1) Z_0\). The following construction works for every \(\beta \ge L - 1\). Reserve \(|c_z| I + c_z ZZZ\) as a separable diagonal. Write \(b = 1 - |c_z|,\ H = |c_x| + |c_y|\), \(C_s = b + \beta X_s\), so \(b + \beta \ge H\). For \(H = 0\) everything is diagonal. Otherwise
\[
 C_s C_{-s} \ge (b + \beta)^2 \ge H^2,\qquad
 \prod_{s\text{ of fixed parity}} C_s \ge (b + \beta)^4 \ge H^4 .
\]
The first inequality uses \(X + 1/X \ge 2\). In the second, expand the product: the four positive \(X_s\) have product one, so their elementary sums of orders one, two, and three are at least \(4, 6, 4\) by AM-GM on singles, complementary pairs, and reciprocals.

For even parity select \(m_s \in [H / C_{-s}, C_s / H]\) of product one. These intervals are nonempty and the lower and upper products bracket one. Explicitly, with remaining target product \(p\), take the larger of the current lower endpoint and \(p\) divided by the product of the later upper endpoints; both product bounds persist for the remaining target. Put \(m_{-s} = 1 / m_s\). Choose positive roots
\[
 k_A^2 = m_{+++} m_{+--},\quad k_B^2 = m_{+++} m_{-+-},\quad
 k_C^2 = m_{+++} m_{--+}.
\]
The product-one condition gives \(\prod_i k_i^{s_i} = m_s\). Filter the two transverse parity pools using local square roots of \(\operatorname{diag}(k_i, 1/k_i)\) as in (7). They consume \(H m_s \le C_s\), leaving a positive diagonal. This argument uses only finite inequalities and square roots (its algebraic capacity core is formalized in Lean 4 as `commonAxis_capacity_bounds`, with even/odd parity weights corresponding to \(X_s\) vs \(1/X_s\)). Taking \(\beta = L - 1\) gives the explicit separable visibility
\[
 t = \frac{Z_0}{Z_0 + L - 1} > \frac{1}{L}
\]
when \(L > 1\) and some boost is nonzero. The identity tuple gives equality, and a separable source stays separable.

**One arbitrary site.** Remove the output unitary and choose scalar normalization \(H_A = I + x\, n \cdot \sigma,\ 0 \le x < 1,\ |n| = 1\). (A singular rank-one limit, when defined, factors off a pure qubit and leaves a two-qubit PPT state, hence is separable.) Since \(\rho_{0, A} = I/2\),
\(Z_A = \operatorname{Tr}((H_A \otimes I) \rho_0) = 1\), and \(H_A^{-1} = (I - x\, n \cdot \sigma) / (1 - x^2)\).
For a nonzero product-nonnegative witness \(W\), normalize \(\operatorname{Tr} W / 8 = 1\). This average over product rays is positive, since otherwise continuity and spanning by product projectors give \(W = 0\). Let \(w\) be its A single-site coefficients and \(D_j\) its three diagonal triple coefficients in the expansion of \(W\). By averaging BC, \(m = |w| \le 1\).

Condition B, C on independent uniform signs along axis \(j\). The conditional A operator has scalar at least the length of its vector. Flip the vector's \(j\)-coordinate by the product of the signs, preserving length. The averaged scalar is one and the averaged vector has \(j\)-coordinate \(D_j\) and other coordinates \(w_k\). Convexity gives \(D_j^2 + m^2 - w_j^2 \le 1\), hence \(|D| \le \sqrt{3 - 2 m^2}\). At \(t = 1/\sqrt{3}\) the witness expectation on the inverse-filtered noisy state multiplied by \(\sqrt{3}\) is at least
\[
 1 - \sqrt{3 - 2 m^2} + (\sqrt{3} - 1)\frac{1 - m x}{1 - x^2} \ge 0.
\]
Indeed with \(z = \sqrt{1 - m^2}\),
\[
 2(1 - m x) - (1 + z)(1 - x^2) = (\sqrt{1 + z}\, x - \sqrt{1 - z})^2,\qquad
 \frac{1 - m x}{1 - x^2} \ge \frac{1 + z}{2} \ge z .
\]
The chord bound for the convex function \(\sqrt{1 + 2 z^2}\) on \([0, 1]\) is \(1 + (\sqrt{3} - 1) z\) (formalized algebraically in Lean 4 as `oneSiteFilter_bloch_bound`). This proves nonnegativity. Separation of the closed separable cone and invertible local congruence finish the proof. \(\square\)

## 7. Open boundary, prior-art attribution, and verification scope

**Unrestricted unequal spectra remain open.** Neither Type I with general unequal nonzero eigenvalues nor Type II with multiple non-collinear filters is settled here. Equation (3) uses equality of all four nonzero eigenvalues. In Theorem 5 the transverse parity construction depends on shared axes, while the one-site witness bound controls only one marginal.

There is a useful geometric obstruction. At any site flatten the Pauli coefficient array into a \(4 \times 16\) matrix with that site's index first. Local invertible congruences act by invertible real changes of operator coordinates and preserve its rank. Each locally transpose-invariant real source has no Y row, so all Type I flattenings have rank at most three. This condition is closed by vanishing of the four-row minors. Every three-axis point of (5) with \(c_x c_y c_z \ne 0\) has rank four at every site, as do its finite invertible filters. Such a point cannot be approached by Type I states. This separation alone implies no bound on the white-noise threshold.

**Coordinates for the full-rank real chart.** For an unnormalized real source \(R = \sum_i [x_i] \otimes [u_i]\) with unit qubit factors, let \(G = U^T F U\) with \(F\) as in (2). Expanding the spin overlap gives
\[
 Q(R / \operatorname{Tr} R) = \frac{2}{(\operatorname{Tr} R)^2}
 \sum_{i < j} \det[x_i, x_j]^2 G_{ij}^2 .
\]
For distinct rays a nonzero off-diagonal is therefore equivalent to positive overlap. Up to ordering, the four real rays may be sent by a real projective map to angles \(0, \pi/2, \theta, \theta + \pi/2\) of the amplitude vector. Indeed in cyclic order the cross-ratio can be taken as \(\sec^2 \theta\), covering \((1, \infty)\), and images of three rays fix the projectivity. Renormalize and absorb the scales in the BC factors. The unique projector relation is now proportional to \((1, 1, -1, -1)\). By (2) this determines \(\operatorname{diag} G\) up to scale and sign. The zero tuple gives product factors only. In the invertible chart normalize the nonzero tuple by scale and ordering. The six off-diagonals together with \(\theta\) give the real chart subject to inertia \((2, 2)\), distinct rays, and entanglement checks. A congruence factorization supplies \(U\). The ambiguity preserves the determinant form on reshaped BC vectors. Its rank-one cone has the two rulings of fixed left or right factor, so after possible transpose the map preserves both. Images of the four matrix units then have form \(d_{ij} a_i b_j^T\). Their sum has rank one, forcing \(\det(d_{ij}) = 0\), and absorbing the factors gives local changes of basis.

**Exact unequal-spectrum probes.** Two genuinely unequal-spectrum probes are provided in `data/unequal.json`. Apply local \(I + j 10^{-9} \sigma\) for \(j = 1, 2, 3\) in site order to the near-planar Type I input with axes \(Y, Y, Y\) or to the equal-axis Type II input with axes \(Y, X, Z\), then renormalize. In each case \(4\rho^2 \ne \rho\). With \(t_b\) the initial contact, the original witness is strictly negative at \(t_b(1 + 10^{-7})\). A filtered product decomposition works at \(t_b f,\ f = 1 - 10^{-7}\), supplemented by the positive product-diagonal residual
\[
 [(1 - t_b f) I - f(1 - t_b) S S^\dagger / \operatorname{Tr}(S \rho_b S^\dagger)] / 8,
\]
where \(S\) is the total filter and \(\rho_b\) the initial state. The resulting outward-rounded intervals for the noise are \((0.29289290257, 0.29289304401)\) and \((0.42264967307, 0.42264978855)\), respectively. The second interval straddles \(1 - 1/\sqrt{3}\).

**Prior results, attribution, and literature-search disclosure.** To our knowledge in searched venues, no prior publication proves the unrestricted Type I projector strict bound \(\lambda_* < 1 - 1/\sqrt{2}\) (Theorem 1), the exhaustive projector-preserving Type II filter classification and non-LMM maximum \(0.3489741105\ldots\) (Theorem 2), the exact rational \(k = 7/6\) symmetric-extension gap on the white-noise ray (Theorem 3), or the single-site unequal-spectrum filter bound (Theorem 5). During literature verification, Hexagon's search API returned HTTP 403 (so coverage of Hexagon was limited to direct paper retrieval and web search); manual inspection of recent Hexagon preprints is therefore recommended before asserting exhaustive priority.

| Source | Established input or overlap | Relation and distinction here |
|---|---|---|
| [1] Garberg, Irgens, and Myrheim (`arXiv:1212.5036`) | Introduced the Type I / Type II split and invariant for three-qubit rank-4 PPT states | Credited for the Type I / Type II framework and invariant. |
| [2] Cheng and Chen (`arXiv:2605.19530`, *Phys. Rev. A* 114, 052454) | UPB-equivalence test for Type I; exhaustive Type II Bell-basis normal form (Theorem 20) | Classification input. We impose equal nonzero eigenvalues after filtering and determine white-noise thresholds. |
| [3] Qian and Zhang (`arXiv:2611.24473`) | Real four-column form (Theorem 16), Bell-block form (Proposition 17), Eq. (9), exact UPB optimum \(3 - 2\sqrt{2}\), Type I local search \(0.2635\), Section 6 Question 1 | Classification input. We resolve Question 1 for all rank-4 PPT projectors (dropping LMM) and two unequal-spectrum Type II subclasses; general spectra remain open. |
| [4, 5] Han and Kye (`arXiv:1610.06645`, Thm 4.1) & Chen, Han, and Kye (`doi:10.1088/1751-8121/aa7f9a`, Thms 2.1, 3.2, eq. 21) | Full separability criterion for all three-qubit X-states (and equal-antidiagonal X-states) | **Type II Cases 1, 2, 3 and common-axis boost criteria are specializations of their theorem** after axis relabelling; our filter-conjugation sufficiency mirrors Lemma 2.5 of [5]. New here: exhaustion of projector-preserving filters, the non-LMM Case 3 optimization (`0.348974...`), and uniform monotonicity for common-axis boosts. |
| [6] McBee (`hexagonmath.org/abs/2612.01728v1`, `doi:10.5281/zenodo.25157991`) | Five-parameter criterion (10), UPB coverage, and Type I LMM supremum \(1 - 1/\sqrt{2}\); no Lean certification | The limit \(1 - 1/\sqrt{2}\) in Type I LMM was known. Our 6D section covers rank-two pair matrices outside that ball; Theorem 4 gives the sharp fixed-\(s\) LMM curve, and Theorem 1 extends strict \(\lambda_* < 1 - 1/\sqrt{2}\) to all non-LMM Type I projectors. |
| [7-12] Busch (1986), Heinosaari et al. (2008), Wolf et al. (2009), Yu et al. (2010), Quintino et al. (2014), Uola et al. (2015) | Standard two-setting qubit joint measurability at visibility \(1/\sqrt{2}\) | Contextualizes Lemma 1. Here we prove an explicit biased-sum slack \(x(1-x)^2 > 0\) giving uniform strict compatibility above \(1/\sqrt{2}\) on compact subintervals of \((0, 1)\). |
| [13] Cianciaruso, Bromley, and Adesso (`arXiv:1507.01600`, *npj QI* 2, 16030) | Three-axis separability octahedron giving \(\lambda_* = 1 - 1/\sqrt{3}\) on equal-axis (5) | The value \(1 - 1/\sqrt{3}\) on (5) was known, and \(I - XXX - YYY - ZZZ\) is already a simpler exact witness. We prove \(1 - 1/\sqrt{3}\) remains the maximum over all Type II projectors (and two unequal-spectrum subclasses), supply an exact \(\mathbb{Q}(\sqrt{3})[i]\) `Sym^2(A)` dual in `data/endpoint.json`, and formalize the two-sided signed octahedron iff in `Init`-only Lean 4. |
| [14] Left-to-Solve PRs `#218909`, `#220627`, `#226884`, `#344082`, `#373837` | Disproofs of a universal \(1 - 1/\sqrt{2}\) bound using Type II \((2, 2, 1)/3\) (\(\lambda_* = 2/5\)); PR `#226884` already gives a Lean proof of the \(2/5\) threshold; PR `#373837` gives an additional \((2, 2, 1)/3\) disproof | Credited as prior art; \((2, 2, 1)/3\) is used only as a control and `Init`-only Lean benchmark (`typeII221_exact_threshold`). |

**Honest verification and Lean 4.36.0 scope.** The global classification theorems here are analytic proofs. The accompanying pure `Init`-only Lean 4.36.0 library (`lean/Rank4PPT/`, zero Mathlib, zero `sorry`, zero `native_decide`) contains **547 explicit theorems** (`440` public + `107` private) and **748 total explicit source declarations** (`547` theorems + `201` definitions, abbreviations, structures, class, inductive, and instance), with **130** major public theorems explicitly listed in `Rank4PPT/AxiomAudit.lean` and all **547 / 547** theorems (and **748 / 748** declarations) audited to depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Specifically:
- **Proved in Lean 4.36.0:** Semantic definitions (`BlochBall`, `ProdState`, `ConvexMixture`, `IsSeparable`, `IsHermitian`, `IsPSD`, `IsPPT`, `IsLMM`), finite-mixture witness separation, 6D section exact Pauli/spin/witness identities and conditional 8-product reconstruction, LMM algebraic backbone (real-filter determinant identity, rank-2 determinant bound, all 8 pair-support lists, fixed-\(s\) cubic bound, two-sided signed `octahedron_separable_iff`), Lemma 1 polynomial gap and \(J\) bounds, **necessity only** for tilted Type I and Type II Case 2, Case 3 quartic necessity (`0 <= y <= 1`) and 16-term sufficiency (for `y < 1` given a fourth root \(k\)), conditional calculus-free cubic global minimizer, exact `k = 7/6` quartic entanglement (`case3_k76_entangled_at_1001`), unequal-spectrum algebraic cores (`oneSiteFilter_bloch_bound`, `commonAxis_capacity_bounds`), and concrete certificates (Shifts UPB, Type I crossing `(4, 0, 1, 1)`, Type II `(2, 2, 1)/3`).
- **Analytic / externally exact-verified outside Lean:** Sufficiency for tilted Type I and Type II Case 2; the unrestricted classification inputs (Qian-Zhang Theorem 16 & Proposition 17, Cheng-Chen Theorem 20, McBee Theorem 1, two-qubit PPT criterion); Kempf-Ness LMM normal-form uniqueness; Hahn-Banach separation in Lemma 1 and compactness strictness in Lemma 2; Bell-basis Hermitian-logarithm filter exhaustion for Type II; real root existence for \(20y^3 + 16y^2 - 3y - 1 = 0\) and fourth-root existence; and the exact \(16 \times 16\) \(\mathbb{Q}[i]\) matrix PSD verification of the `k = 7/6` symmetric extension (verified in `verification/verify_all.py`).

## 8. Reproduction and references

From the repository root, run:

```sh
python3 verification/verify_all.py
cd lean && lake build && lake env lean Rank4PPT/AxiomAudit.lean
python3 verification/audit_lean_axioms.py
python3 verification/make_figures.py
```

The standalone verifier `verification/verify_all.py` requires only Python 3 standard library (and automatically performs additional rigorous interval checks if `python-flint` is installed). It checks all 9 exact algebraic state certificates in `data/`, reconstructs and verifies the \(16 \times 16\) exact rational \(\mathbb{Q}[i]\) symmetric extension at \(k = 7/6\) from both the printed formula in Section 4 and `data/extension.json` across all 16 partial transposes, checks the Chen-Han-Kye eq. (21) specialization on Cases 1-3, verifies the 50-decimal-place constants via 300 exact rational bisections plus 100-digit arithmetic, and runs 12 hostile negative controls (including verifying that the defective uniform-phase block \((1+i)J_4\) produces an indefinite matrix).

The illustrative dashed curve in Figure 2 uses `data/extension_curve.csv` (136 single-threaded Clarabel solves on the 12-dimensional symmetric support, of which 134 reported `optimal_inaccurate` with maximum constraint violation below \(3.3 \times 10^{-10}\)). None of the exact algebraic or analytic theorems depend on this numerical scan.

### References

1. K. E. Garberg, B. Irgens, and J. Myrheim, *Three-qubit entangled states with positive partial transpose*, [arXiv:1212.5036](https://arxiv.org/abs/1212.5036) (2012).
2. S. Cheng and L. Chen, *Classification of three-qubit rank-4 PPT states*, [arXiv:2605.19530](https://arxiv.org/abs/2605.19530), *Physical Review A* **114**, 052454 (2026), [doi:10.1103/5672-djvn](https://doi.org/10.1103/5672-djvn).
3. L. Qian and L. Zhang, *Bound entanglement as a trigonometric moment problem*, [arXiv:2611.24473](https://arxiv.org/abs/2611.24473) (2026), Theorem 16 and Proposition 17.
4. K. H. Han and S.-H. Kye, *The role of phases in detecting three-qubit entanglement*, [arXiv:1610.06645](https://arxiv.org/abs/1610.06645) (2016), Theorem 4.1.
5. L. Chen, K. H. Han, and S.-H. Kye, *Separability criterion for three-qubit states with a four dimensional norm*, *Journal of Physics A: Mathematical and Theoretical* **50**, 345303 (2017), [doi:10.1088/1751-8121/aa7f9a](https://doi.org/10.1088/1751-8121/aa7f9a), [arXiv:1705.05557](https://arxiv.org/abs/1705.05557), Theorems 2.1 and 3.2, eq. (21), Lemma 2.5.
6. C. McBee, *Two correlation matrices decide separability in a three-qubit family*, [hexagonmath.org/abs/2612.01728v1](https://hexagonmath.org/abs/2612.01728v1), [doi:10.5281/zenodo.25157991](https://doi.org/10.5281/zenodo.25157991) (2026), Theorem 1.
7. P. Busch, *Unsharp reality and joint measurements for spin observables*, *Physical Review D* **33**, 2253 (1986), [doi:10.1103/PhysRevD.33.2253](https://doi.org/10.1103/PhysRevD.33.2253).
8. T. Heinosaari, D. Reitzner, and P. Stano, *Notes on joint measurability of quantum observables*, *Foundations of Physics* **38**, 1133-1147 (2008), [arXiv:0811.0783](https://arxiv.org/abs/0811.0783).
9. M. M. Wolf, D. Perez-Garcia, and C. Fernandez, *Measurements incompatible in quantum theory cannot be measured jointly in any other no-signaling theory*, *Physical Review Letters* **103**, 230402 (2009), [doi:10.1103/PhysRevLett.103.230402](https://doi.org/10.1103/PhysRevLett.103.230402).
10. S. Yu, N. Liu, L. Li, and C. H. Oh, *Joint measurement of two unsharp observables of a qubit*, *Physical Review A* **81**, 062116 (2010), [arXiv:0805.1538](https://arxiv.org/abs/0805.1538).
11. M. T. Quintino, T. Vertesi, and N. Brunner, *Joint measurability, Einstein-Podolsky-Rosen steering, and Bell nonlocality*, *Physical Review Letters* **113**, 160402 (2014), [doi:10.1103/PhysRevLett.113.160402](https://doi.org/10.1103/PhysRevLett.113.160402).
12. R. Uola, C. Budroni, O. Guhne, and J.-P. Pellonpaa, *One-to-one mapping between steering and joint measurability problems*, *Physical Review Letters* **115**, 230402 (2015), [doi:10.1103/PhysRevLett.115.230402](https://doi.org/10.1103/PhysRevLett.115.230402).
13. M. Cianciaruso, T. R. Bromley, and G. Adesso, *Accessible quantification of multiparticle entanglement*, *npj Quantum Information* **2**, 16030 (2016), [arXiv:1507.01600](https://arxiv.org/abs/1507.01600), [doi:10.1038/npjqi.2016.30](https://doi.org/10.1038/npjqi.2016.30).
14. Left-to-Solve (`lefttosolve2/open-math-agents`), PRs [#218909](https://github.com/lefttosolve2/open-math-agents/pull/218909), [#220627](https://github.com/lefttosolve2/open-math-agents/pull/220627), [#226884](https://github.com/lefttosolve2/open-math-agents/pull/226884), [#344082](https://github.com/lefttosolve2/open-math-agents/pull/344082), and [#373837](https://github.com/lefttosolve2/open-math-agents/pull/373837) (2026).
15. M. Horodecki, P. Horodecki, and R. Horodecki, *Separability of mixed states: necessary and sufficient conditions*, *Physics Letters A* **223**, 1-8 (1996), [arXiv:quant-ph/9605038](https://arxiv.org/abs/quant-ph/9605038).
16. C. H. Bennett et al., *Unextendible product bases and bound entanglement*, *Physical Review Letters* **82**, 5385 (1999), [arXiv:quant-ph/9808030](https://arxiv.org/abs/quant-ph/9808030).
17. S. Bravyi, *Unextendible product bases and locally unconvertible bound entangled states*, *Quantum Information Processing* **3**, 309-329 (2004), [arXiv:quant-ph/0310172](https://arxiv.org/abs/quant-ph/0310172).
