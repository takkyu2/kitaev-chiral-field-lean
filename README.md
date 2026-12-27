# Weak-Field Chiral Spin Liquid in the Kitaev Honeycomb Model

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Module inventory](docs/Modules.md) ·
[Verification](docs/Verification.md) · [Metadata](formalization.yaml) ·
[Citation](CITATION.cff)

This standalone Lean 4.36.0 / Mathlib v4.36.0 formalization proves
[`Kitaev.theorem_I`](Solution.lean#L87) (together with fifteen additional
corollaries in [`Solution.lean`](Solution.lean#L95)), establishing the
weak-field chiral spin-liquid phase of the microscopic spin-1/2 Kitaev
honeycomb model across an open neighborhood of the isotropic point
$(K_x, K_y, K_z) = (1, 1, 1)$ under simultaneous isotropic Heisenberg exchange
$J$, a uniform magnetic field $\mathbf{h} = (h_x, h_y, h_z)$ with
$h_x h_y h_z \ne 0$, and an optional explicit three-spin chiral coupling
$\kappa$.

Whereas the companion formalization
[`kitaev-gap-lean`](https://github.com/takkyu2/kitaev-gap-lean) treats the
four-state Abelian toric-code band in the strongly anisotropic regime
$|K_x| + |K_y| < K_z$ ($K_x K_y \ne 0$), the present work treats the gapless Dirac regime around
isotropy, where a weak magnetic field opens a bulk chiral mass only at third
order while breaking every six-spin hexagonal plaquette conservation law
([`Claim.broken_flux`](Chiral/SlowTheorem.lean#L50)). Acting directly on the
full $2^{2L^2}$-dimensional physical spin Hilbert space of even $L \times L$
periodic tori with no restriction to a fixed flux sector, the proof establishes
a rank-3 ground-state band with exponential splitting $C K L^2 e^{-a L}$, sharp
asymptotics for the fourth-level many-body gap
$\mathcal{M} = 4 S_X g(X) |h_\Pi| / K^2$ (and $\mathcal{M} = 4 K S_X |z|$ with
explicit three-spin coupling $\kappa$), a rigorous two-sided enclosure
$611.78 \le g(1,1,1) \le 612.26$ for the isotropic cubic response coefficient,
exponential local indistinguishability on balls of radius $\lfloor L/32 \rfloor$,
exponential decay of connected spin correlations in arbitrary band states, a
unique infinite-plane periodic GNS vacuum with a self-adjoint gapped generator,
continuous quasi-local unitary band transport along spatially modulated paths
with a uniform spectral gap, transported spin-string covariances and full
even-order Wick limits recovering an effective Majorana CAR algebra whose
occupied Bloch projector has oriented regular-value degree and integrated Berry
curvature both equal to $\mathrm{sgn}(h_\Pi)$ for $\kappa = 0$ and
$\mathrm{sgn}(z)$ in the mixed regime, Ising
fusion and crossing relations on strip-localized spin operators, and
differential fourth-gap spectroscopy.

All proofs depend solely on Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`), and [`Kitaev.theorem_I`](Solution.lean#L87)
is independently verified by both Lean 4.36.0's default kernel and
`con-ron --jobs=2 --verified` (89,765 exported declarations accepted; see
[docs/Verification.md](docs/Verification.md)).

## Model and normalization

Each unit cell $r \in (\mathbb{Z} / L\mathbb{Z})^2$ of an even $L \times L$
periodic honeycomb torus hosts two spin-1/2 sites $A_r$ (`Bool.false`) and
$B_r$ (`Bool.true`). From $A_r$, the $x$, $y$, and $z$ bonds connect to
$B_{r + e_1}$, $B_{r + e_2}$, and $B_r$, respectively, with every undirected
bond counted once. The Pauli matrices $\sigma_i^x, \sigma_i^y, \sigma_i^z$
(indexed by `Axis = Fin 3`, with `Bool.false` encoding spin up and
$\sigma^y \lvert \uparrow \rangle = \mathrm{i} \lvert \downarrow \rangle$) have
eigenvalues $\pm 1$. Writing $n_a(i)$ for the neighbor of site $i$ across its
$a$-type bond and adding axis indices modulo $3$, set
$T_{i,a} = \sigma_{n_a(i)}^a \sigma_i^{a+2} \sigma_{n_{a+1}(i)}^{a+1}$. On the
full $2^{2L^2}$-dimensional spin space, the microscopic Hamiltonian
[`spinH`](Challenge.lean#L94) is

$$
H
  = -\sum_{\langle i, j \rangle_a} K_a \sigma_i^a \sigma_j^a
    + J \sum_{\langle i, j \rangle} \sum_{b \in \{x, y, z\}} \sigma_i^b \sigma_j^b
    - \sum_{i} \sum_{a \in \{x, y, z\}} h_a \sigma_i^a
    - \kappa \sum_{i} \sum_{a \in \{x, y, z\}} T_{i, a},
$$

so the explicit three-spin chirality operator has six summands per unit cell.
For any finite-dimensional operator $A$, [`E`](Challenge.lean#L61) indexes the
sorted real parts of the roots of the characteristic polynomial with
multiplicity, starting at $k = 1$; for every Hermitian matrix with an
orthonormal eigenbasis $D$ satisfying [`Diagonalizes`](Challenge.lean#L65),
$E_1 \le E_2 \le \dots$ are its exact eigenvalues, and [`band`](Challenge.lean#L70)
is the rank-3 orthogonal projector $P$ onto the first three eigenvectors. For
any $L \ge 2$, [`Claim.broken_flux`](Chiral/SlowTheorem.lean#L50) proves that
$h_x h_y h_z \ne 0$ implies $[H, W_p] \ne 0$ for every hexagonal plaquette
operator $W_p$.

Define the exchange energy scale, normalized exchange triple, $\ell^1$ field
strength, and field product by

$$
K = \max_{a \in \{x, y, z\}} K_a > 0, \qquad
X_a = \frac{K_a}{K}, \qquad
\lambda = \frac{|h_x| + |h_y| + |h_z|}{K}, \qquad
h_\Pi = h_x h_y h_z.
$$

Put $x = X_x / X_z$, $y = X_y / X_z$,
$f_X(k_1, k_2) = 1 + x e^{\mathrm{i} k_1} + y e^{\mathrm{i} k_2}$, and
$S(k_1, k_2) = \sin k_1 - \sin k_2 + \sin(k_2 - k_1)$. At both Dirac zeros of
$f_X$ on the Brillouin torus, $|S(k_1, k_2)|$ takes the same value
$S_X = \mathrm{Bloch.strength}(x, y)$ ([`nodeFactor`](Challenge.lean#L352)),
with $4 S_{(1, 1, 1)} = 6\sqrt{3}$.

## Main theorem (`Kitaev.theorem_I`)

[`Claim.TheoremI`](Challenge.lean#L734) asserts the existence of a single
neighborhood radius $\rho \in (0, 1/80]$ and a single real-valued cubic
response function $g$ on $\mathbb{R}^3$, fixed prior to all perturbation
parameters and system sizes, satisfying five coupled properties:

1. **Calibration and isotropic enclosure** ([`Claim.Calibration`](Challenge.lean#L615)).
   On the open box $\max_a |X_a - 1| < \rho$ (`Window ρ X`), $g$ is strictly
   positive and globally Lipschitz, and satisfies

   ```math
   611.78 \le g(1, 1, 1) \le 612.26, \qquad
   610.78 \le g(X) X_z^2 \le 613.26, \qquad
   1 \le S_X \le 3, \qquad
   4 S_{(1, 1, 1)} = 6\sqrt{3},
   ```

   with $f_X(z, w) = 0$ and $|S(z, w)| = S_X$ at a point $(z, w)$ on the unit
   torus.

2. **Pure weak magnetic field with Heisenberg exchange**
   ([`Claim.Magnetic`](Challenge.lean#L693) and
   [`Claim.Directions`](Challenge.lean#L701)).
   Set $\kappa = 0$. For any fixed $C \ge 0$, $\beta > 0$, and $0 < \eta < 1$,
   there exist $A, \delta > 0$ such that every input with $K > 0$,
   $\max_a |X_a - 1| < \rho$, $0 < \lambda < \delta$,
   $|h_\Pi| \ge \beta (K \lambda)^3$, and $|J| \le C K \lambda$ (allowing both
   signs of $J$) lies in the chiral phase [`Claim.Phase`](Challenge.lean#L670)
   with leading gap scale, relative error, and chirality orientation

   ```math
   \mathcal{M} = \frac{4 S_X g(X) |h_\Pi|}{K^2}, \qquad
   e = A \lambda^{1 - \eta}, \qquad
   \nu = \mathrm{sgn}(h_\Pi).
   ```

   In particular, for every fixed vector $v \in \mathbb{R}^3$ with
   $v_x v_y v_z \ne 0$, the theorem holds uniformly for both signs of
   $\mathbf{h} = t v$ ($t \ne 0$) and $|J| \le C K \lambda$ once
   $\lambda < \delta$.

3. **Mixed field and explicit three-spin cancellation**
   ([`Claim.Mixed`](Challenge.lean#L686)).
   Define the combined perturbation size and signed leading mass

   ```math
   q = \max\!\left\{\frac{|J| + \|\mathbf{h}\|_1}{K},\,
                    \left(\frac{|\kappa|}{K}\right)^{1/3}\right\},
   \qquad
   z = \frac{\kappa}{K} + g(X)\frac{h_\Pi}{K^3}.
   ```

   For every fixed $c > 0$, $3 \le r < 4$, and $0 < \tau < 4/r - 1$, there
   exist $A, \delta > 0$ such that whenever $K > 0$,
   $\max_a |X_a - 1| < \rho$, $0 < q' < \delta$, $q \le q'$, and
   $|z| \ge c (q')^r$ (including opposite signs of $\kappa$ and $h_\Pi$
   canceling to any fixed order strictly below four), the system satisfies
   [`Claim.Phase`](Challenge.lean#L670) with

   ```math
   \mathcal{M} = 4 K S_X |z|, \qquad
   e = A |z|^\tau, \qquad
   \nu = \mathrm{sgn}(z).
   ```

4. **Finite-volume band, infinite-plane GNS gap, bulk Chern number, and Ising
   fusion** ([`Claim.Phase`](Challenge.lean#L670)).
   For every fixed admissible coupling tuple, there exist $C, a > 0$ (which may
   depend on the fixed couplings, whereas $A$ was fixed earlier) and a side
   threshold such that on all sufficiently large even tori $L$:
   - **Three-state band and spectral gap** ([`Claim.FiniteBand`](Challenge.lean#L626)):
     the lowest three eigenvectors span a rank-3 projector $P$ with
     $E_3 - E_1 \le C K L^2 e^{-a L}$,
     $E_4 - E_3 \ge \mathcal{M}/2 > 0$, and
     $|(E_4 - E_3)/\mathcal{M} - 1| \le e$.
   - **Local indistinguishability and clustering** ([`WeakSpin.SpinBand`](Challenge.lean#L374)):
     for every operator $O$ commuting with all spins outside a cell ball of
     radius $\lfloor L/32 \rfloor$, there exists $w \in \mathbb{C}$ such that
     $\|P O P - w P\| \le C e^{-a L} \|O\|$; and for every density matrix $R$
     supported in the band ($P R = R$), all sites $i, j$, and all axes $b, b'$,
     $|\langle \sigma_i^b \sigma_j^{b'} \rangle_R - \langle \sigma_i^b \rangle_R \langle \sigma_j^{b'} \rangle_R| \le C e^{-a \, d(i,j)}$,
     where $d(i, j)$ is the periodic sup-norm cell distance.
   - **Infinite-plane periodic GNS representation** ([`Claim.Plane`](Challenge.lean#L630)):
     all local spin expressions have a common periodic limit across all band
     states, centers, and large even tori, represented by a cyclic GNS triple
     $(\mathcal{E}, \pi, \Omega)$ with a self-adjoint generator $H_\infty$
     satisfying $H_\infty \Omega = 0$, unique zero-energy eigenvector $\Omega$,
     quadratic-form gap at least $\mathcal{M}/2$ orthogonal to $\Omega$, and a
     norm-controlled two-sided resolvent on $\{z \in \mathbb{C} \setminus \{0\} : \mathrm{Re}\, z < \mathcal{M}/2\}$.
   - **Spatially modulated gapped path and quasi-local band transport**
     ([`Claim.Road`](Challenge.lean#L642)):
     an explicit cubic-polynomial homotopy $M(t)$ connects a rescaled exactly
     solvable chiral reference Hamiltonian $M(0)$ to $M(1) = H_L$, remains
     gapped by at least $\mathcal{M}/2$ for every slowly varying spatial
     profile $0 \le s_p \le 1$ with $L |s_p - s_q| \le 64 \, d(p, q)$
     ([`Thermal.Slow`](Challenge.lean#L155)), and admits a continuous unitary
     path $A(t)$ satisfying [`Continuation.Follows`](Challenge.lean#L336) with
     two-sided super-polynomial locality bounds at every inverse power.
   - **Effective Majorana CAR algebra, Berry curvature, and bulk Chern number**
     ([`Effective.line`](Challenge.lean#L304),
     [`WeakSpin.WickLimit`](Challenge.lean#L408),
     [`BulkCAR.FullWick`](Challenge.lean#L546),
     [`BulkCAR.SpinCAR`](Challenge.lean#L591)):
     transported microscopic spin strings determine three orthonormal twisted
     pure states spanning the band whose plane Fourier covariance uniquely
     recovers the smooth rank-1 occupied projector $P_-(k_1, k_2)$ of the
     two-band Majorana symbol. With angular order $(k_1, k_2)$ and sublattice
     order $(A, B)$, both the regular-value north-pole degree
     [`Bloch.chern`](Challenge.lean#L202) and the integrated Berry curvature
     [`Bloch.berry`](Challenge.lean#L217) equal $\nu$:

     ```math
     \mathrm{deg}(P_-)
       = \frac{1}{2\pi} \int_{(-\pi, \pi]^2}
           \mathrm{Im}\,\mathrm{Tr}\!\left(P_- [\partial_1 P_-, \partial_2 P_-]\right)
           \mathrm{d}^2 k
       = \nu \in \{+1, -1\}.
     ```

     All finite even spin-string words converge to the quasi-free Wick
     expansion for $P_-$, the cyclic infinite-plane spin representation carries
     the even Majorana CAR algebra (with odd operators on its direct sum), and
     a transported three-spin sum at cell $0$ has expectation sign $\nu$
     uniformly across all band states.
   - **Ising fusion and crossing relations on strip operators**
     ([`Claim.Fusion`](Challenge.lean#L662)):
     for each torus direction $a \in \{0, 1\}$, two band-preserving Hermitian
     operators $F_a, S_a$ satisfy $F_a^2 = P$, $F_a S_a = S_a F_a = S_a$,
     $S_a^2 = P + F_a$, and $F_a S_{\neg a} = -S_{\neg a} F_a \ne 0$; each
     admits a Hermitian representative $V$ ($V P = P V = F_a$ or $S_a$)
     approximated in operator norm faster than every inverse power of $L$ by a
     Hermitian operator $Y$ of norm $\le 1$ (for $F_a$) or $\le \sqrt{2}$ (for
     $S_a$) supported on a strip of half-width $5\lfloor \sqrt{L} \rfloor + 2$
     normal to direction $a$.

5. **Differential fourth-gap spectroscopy**
   ([`Claim.Spectroscopy`](Challenge.lean#L721)).
   Keeping $(K, J, \mathbf{h})$ and the even torus side $L = 2(n + 1)$ fixed,
   shift $\kappa \mapsto \kappa \pm 27 K q^3$ (with $q$ evaluated before the
   shift) and form the half-difference
   $D_n = \frac{1}{2}\bigl(\Delta_n^+ - \Delta_n^-\bigr)$ of the two fourth
   gaps (`Claim.contrast`). For every $0 < \eta < 1$, there exist $A, \delta > 0$
   such that whenever $K > 0$, $\max_a |X_a - 1| < \rho$, and $0 < q < \delta$,
   $|D_n - 4 K S_X z| \le A K q^{4 - \eta}$ holds eventually in $n$, even at
   exact leading cancellation $z = 0$. Moreover, for fixed $c > 0$,
   $3 \le r < 4$, and $0 < \tau < 4/r - 1$, there exist $A, \delta > 0$ such
   that whenever $K > 0$, $\max_a |X_a - 1| < \rho$, $0 < q < \delta$, and
   either $|z| \ge c q^r$ or $|D_n| \ge c K q^r$ holds along an unbounded
   sequence of even sizes, the central system satisfies
   [`Claim.Phase`](Challenge.lean#L670) with $\nu = \mathrm{sgn}(D_n)$ and
   $|D_n|$ estimates the central fourth gap with relative error $O(|z|^\tau)$.

## Additional corollaries in `Solution.lean` and `Chiral/`

Beyond `Kitaev.theorem_I`, [`Solution.lean`](Solution.lean#L95) and `Chiral/`
prove and axiom-audit the following corollaries (compiled and audited in
[`docs/verification/axioms.log`](docs/verification/axioms.log) and
[`docs/verification/interface.log`](docs/verification/interface.log)):

| Result | Entry point |
| --- | --- |
| Physical fourth-gap identification and uniqueness of $g$ on normalized $X \in W_\rho$ | [`Claim.observed_limit`](Solution.lean#L95), [`Claim.unique_coefficient`](Solution.lean#L99) |
| Opposite chirality signs across cubic cancellation with $J = t > 0$, $\kappa < 0$ | [`Claim.opposite_signs`](Solution.lean#L105) |
| Enlarged Heisenberg exchange $\lvert J \rvert/K \le C \lambda^a$ for $3/4 < a \le 1$ | [`Claim.larger_exchange`](Solution.lean#L115) |
| Ordered gap limits for variable exchange/direction and isotropic interval $(6357.8, 6362.8)$ | [`Claim.response_family`](Solution.lean#L126), [`Claim.isotropic_family`](Solution.lean#L136), [`Claim.cancellation_family`](Solution.lean#L147) |
| Differential extraction of $g$ and error-tolerant phase readout | [`Claim.probe_coefficient`](Solution.lean#L157), [`Claim.probe_phase`](Solution.lean#L167) |
| Isospectral opposite-chirality mirror pair resolved by a single positive bias (under pure-magnetic hypotheses) | [`Claim.isospectral`](Solution.lean#L181), [`Claim.single_bias`](Solution.lean#L190) |
| Full $S_3$ axis-permutation invariance of $S_X$ and $g(X)$ on normalized $X \in W_\rho$, and uniform open numerical window | [`Claim.axis_symmetry`](Solution.lean#L199), [`Claim.open_window`](Solution.lean#L206) |
| Variable-exponent boundary function $\varepsilon(q) \downarrow 0$ beyond every fixed $r < 4$ and $a > 3/4$ | [`Claim.near_fourth`](Solution.lean#L219), [`Claim.Boundary.Branches.gap`](Chiral/BoundaryLimits.lean#L42) |
| Uniform cutoff, error constant, spatial band, and `limsup` over compact direction sets | [`Claim.compact_directions`](Solution.lean#L226) |
| Uniform three-state band and Chern invariant along all spatially stopped profiles | [`Claim.spatial_mixed`](Chiral/SpatialResults.lean#L26), [`Claim.spatial_magnetic`](Chiral/SpatialResults.lean#L58), [`Claim.slow_gap`](Chiral/SlowTheorem.lean#L24) |
| Infinite-plane GNS gap improved to $\limsup_{L\text{ even}}(E_4 - E_3)$ and structure-factor sum rule | [`Claim.Phase.upper_plane`](Chiral/FourthPlane.lean#L52), [`Claim.Phase.structure_factors`](Chiral/MomentumBound.lean#L28) |
| Finite-radius truncated local chirality probe uniformly over the band | [`Claim.Phase.readout`](Chiral/TriadPhase.lean#L26) |

## Scope boundaries

- The neighborhood radius $\rho \in (0, 1/80]$ and perturbation cutoffs
  $\delta > 0$ are existential; no practical numerical threshold for the field
  strength is claimed.
- At fixed nonzero couplings, the fourth-gap asymptotic is an eventual
  two-sided relative bound along even torus sizes $L = 2(n + 1)$, without
  asserting convergence of $E_4 - E_3$ as $L \to \infty$ or identifying a sharp
  two-particle threshold on the infinite plane.
- Coordinate planes $h_x h_y h_z = 0$ at $\kappa = 0$, quartic or stronger
  cancellation $|z| = O(q^4)$, and odd torus periods $L$ are outside the claim.
- The Chern number and Ising fusion rules pertain to the transported effective
  Majorana covariance and microscopic band projectors; quantized thermal Hall
  conductance, braiding of pinned vortices, and full superselection-sector
  classification are separate questions.

## Verification and reproduction

Offline integrity and static contract checks (no Lean invocation required):

```bash
python3 -B scripts/check.py --manifest
sha256sum -c --quiet docs/verification/sources.sha256
```

Full Linux x86-64 verification and dual-kernel Lake Comparator replay
(requiring Lean 4.36.0, pinned Mathlib `v4.36.0`, `bubblewrap`, and Palomar's
`con-ron` binary):

```bash
PALOMAR=/opt/palomar/PalomarSubmission VERIFY_JOBS=4 ./scripts/verify.sh
python3 -B scripts/record_compare.py
```

See [docs/Verification.md](docs/Verification.md) for the complete Linux VM
verification logs, timings, memory footprint, and SHA-256 input manifests.
