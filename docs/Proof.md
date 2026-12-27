# Proof Guide

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Module inventory](Modules.md) ·
[Verification](Verification.md)

This document traces the mathematical architecture of the Lean 4.36.0 proof of
[`Kitaev.theorem_I`](../Solution.lean#L87) and its corollaries across the
1,084 solution modules (`Solution.lean` and 1,083 modules under `Chiral/`).
Every step is proved inside the physical $2^{2L^2}$-dimensional spin Hilbert
space of even $L \times L$ periodic honeycomb tori without external axioms or
numerical fits.

## 1. Microscopic spin model and solvable chiral reference

The model definitions in [`Challenge.lean`](../Challenge.lean#L21) and
[`Chiral/MainStatement.lean`](../Chiral/MainStatement.lean#L21) place two
spin-1/2 sites $(r, A)$ and $(r, B)$ in each unit cell
$r \in (\mathbb{Z}/L\mathbb{Z})^2$ and define the full Kitaev--Heisenberg--field--chirality
Hamiltonian `spinH` in the Pauli ($\pm 1$) convention.

- **Exact plaquette representation and loss of flux conservation.**
  [`Chiral/Spin.lean`](../Chiral/Spin.lean#L914) proves the six-spin hexagonal
  plaquette identity `W_hexagon` directly in the full spin algebra, without
  restricting to aligned $z$-dimers, and
  [`Claim.broken_flux`](../Chiral/SlowTheorem.lean#L50) proves that
  $h_x h_y h_z \ne 0$ breaks $[H_L, W_p] = 0$ on every plaquette whenever
  $L \ge 2$.
- **Sector-free flux penalties and exact parity counting.**
  Starting from the dressed loop algebra (`Chiral/SpinLift.lean`,
  `Chiral/Clifford.lean`), the proof compares all flux configurations on the
  even torus using phase-averaged log-determinant inequalities
  (`Chiral/PhaseAverage.lean`, `Chiral/FluxCost.lean`, `Chiral/FluxGap.lean`)
  with no static-gauge projection. In the zero-flux sector of the reference
  Hamiltonian `exactH L x y κ` (for $x, y \in [4/5, 6/5]$ and
  $0 < |\kappa| \le (84 \cdot 2^{480})^{-1}$ on sufficiently large even tori),
  fermion-parity counting on even $L \times L$ tori (`Chiral/Parity.lean`,
  `Chiral/Winding.lean`) eliminates the periodic vacuum and leaves an
  exponentially split three-state ground band corresponding to the three
  nonperiodic boundary-twist sectors, while the periodic sector requires one
  bulk quasiparticle excitation of energy near the Dirac gap $4 S_X |\kappa|$
  (providing an upper bound on $E_4$ matched by an independent lower bound). Boundary-phase estimates (`Chiral/Splitting.lean`,
  `Chiral/Explicit.lean`, `Chiral/GapLimit.lean`, `Chiral/LocalBand.lean`)
  establish exponential three-state splitting, fourth-level gap asymptotics,
  and local indistinguishability for the reference model.

## 2. Third-order star resolvent and rigorous isotropic enclosure

For the pure magnetic field ($\kappa = 0$), first-order magnetic insertions
are time-reversal-odd and vanish upon projection onto the zero-flux subspace,
while second-order insertions are time-reversal-even and collapse onto single
bonds without opening a Dirac gap; the chiral mass opens first at third order
through cyclic products of three field components around a vertex star,
retaining the exact flipped-bond energy denominators.

- **One-edge flip cost and 14-node quadrature.**
  On the isotropic lattice, flipping a single $z$-bond changes the $L^2 \times L^2$
  sublattice hopping block by a rank-1 defect (rank-2 on the $2L^2 \times 2L^2$
  Hermitian Majorana matrix; `Chiral/OneFlip.lean`, `Chiral/SpinInverse.lean`).
  An exact 14-node rational quadrature polynomial (with 14 lower and 29 upper
  rational bracketing endpoints) stored in [`Chiral/Nodes14.lean`](../Chiral/Nodes14.lean)
  (independently reconstructed by [`scripts/find_quadrature.py`](../scripts/find_quadrature.py)
  and [`scripts/witnesses.py`](../scripts/witnesses.py), while verified inside
  Lean solely by integer arithmetic) bounds the single-bond flip energy cost
  from below by $0.21904$ for $L \ge 29$ (`Chiral/OneFlip.lean`). Separately,
  combinatorial return-walk recurrences (`Chiral/WalkAnchors.lean`,
  `Chiral/HalfBound.lean`, `Chiral/OddBoxes.lean`, `Chiral/VacuumGrid.lean`)
  certify 62 odd vacuum moment intervals used in the spoke calculation.
- **Common and transverse spoke projection.**
  Testing the third-order star response and its adjoint on cyclic Jacobi
  channels (`Chiral/BathData.lean`, `Chiral/SpokeJacobi.lean`) decomposes the
  three bond directions around a vertex into a symmetric common mode and three
  spoke-indexed transverse packets whose sum vanishes (spanning two independent
  transverse directions; `Chiral/SpokePacket.lean`,
  `Chiral/SpokeProjection.lean#L38`, `Chiral/SpokeAccurate.lean#L65`). A spare-orbital annihilator subspace
  (`emptyRay` in `Chiral/SpokeEmpty.lean`) stays invariant under the exact
  resolvents, producing an exact factor $(-1/2)^n$ for words of length $n$ in
  transverse letters (`Chiral/SpokeProjection.lean#L68`,
  `Chiral/SpokeRotate.lean`). Sharing the scalar `common_mode`
  identity before assembling spin matrices keeps kernel checking fast and well
  within memory limits. Integer certificates on four finite columns
  (`Chiral/SpokeCheckW.lean`, `Chiral/SpokeChecks.lean`) plus vacuum-seminorm
  and weighted Gram-form remainder bounds prove [`Defect.Plane.spoke_mass`](../Chiral/SpokeMass.lean#L32)
  and [`WeakSpin.spoke_unit`](../Chiral/SpokeMass.lean#L41):

  ```math
  611.78 \le g(1, 1, 1) \le 612.26.
  ```

- **Local Dirac-node response and Lipschitz open neighborhood.**
  Matching the periodic-vacuum calculation with a time-filtered local response
  at the Dirac nodes (`Chiral/PlaneJet.lean`, `Chiral/EchoJet.lean`,
  `Chiral/StarMass.lean`) extends $g(X)$ to an open box
  $\max_a |X_a - 1| < \rho$ with $\rho \in (0, 1/80]$
  ([`Chiral/FieldPatch.lean`](../Chiral/FieldPatch.lean#L28)). Lipschitz
  estimates (`Chiral/MassMotion.lean`,
  [`Chiral/FieldPatch.lean`](../Chiral/FieldPatch.lean#L138)) yield
  $610.78 \le g(X) X_z^2 \le 613.26$ and $1 \le S_X \le 3$ uniformly on the
  window.

## 3. Normal form, local excitation counts, and uniform spatial gap

Absorbing the second-order Dirac-node shift and the third-order chiral mass
into the reference Hamiltonian `exactH` produces a cubic-polynomial path
`rampH Q x y m B s` (`Challenge.lean#L392`) whose conjugated normal form splits
into low-energy-annihilating gate terms, an $O(q^2)$ source envelope (containing
both time-reversal-even terms such as $J h_a^2$ and cubic odd-remainder terms
proportional to $h_\Pi$), and an $O(q^4)$ tail
(`Chiral/DriveNormal.lean`, `Chiral/BareGap.lean`).
This quartic tail sets the sharp threshold $r < 4$ in `Claim.Mixed` and
$a > 3/4$ in `Claim.larger_exchange`.

- **Volume-independent relative form bound from local excitation counts.**
  High-energy components of each local interaction term are absorbed by local
  flux and one-particle occupation projectors (`Chiral/ShellPrice.lean`,
  `Chiral/ShellRelative.lean`, `Chiral/SoftTransfer.lean`). For any fixed
  exponent $K_0 \in \mathbb{N}$, all sufficiently large $N$,
  $e_{\ast} \in (0, 1]$ with $N^{K_0} e_{\ast} \ge 1$, $x, y \in [4/5, 6/5]$,
  $0 < |\kappa| \le \kappa_{\max}$, sufficiently large even $L$, and every
  family of Hermitian spin terms $T_p$ satisfying $\lVert T_p \rVert \le a$,
  the sixth-moment exterior Pauli-truncation bound
  $`\lVert \mathrm{loss}_{(p, A), s}(T_p) \rVert (s + 1)^6 \le a (N^8 / e_{\ast})^6`$
  (`LocalSix`), and $T_p \Pi_{\le E_1 + 2 e_{\ast}} = 0$ (annihilating all
  eigenstates of $H_{\ast}$ with eigenvalue at most $E_1 + 2 e_{\ast}$, with no
  translation-invariance or path-gap assumption),
  [`Shell.low_relative`](../Chiral/LowRelative.lean#L28) proves the
  volume-independent operator-order bound

  ```math
  \pm \sum_p T_p \le 2 \cdot 10^{12} \, a \, N^{22} e_{\ast}^{-3} (H_{\ast} - E_1).
  ```

- **Iterative low-mode elimination and residual interpolation.**
  Terms acting on low-energy columns are lifted to a common local spin
  representation valid simultaneously across all torus sectors
  (`Chiral/OrbitNorm.lean`, `Chiral/LongLift.lean`, `Chiral/PowerLift.lean`)
  and eliminated through finitely many local unitary conjugations
  (`Chiral/RoundStep.lean`, `Chiral/PowerPlan.lean`,
  `Chiral/PlanIteration.lean`, `Chiral/PlanEstimate.lean`), followed by residual interpolation
  ([`FinalStep.Segment.finish`](../Chiral/LastGap.lean#L50)). Choosing the
  scale hierarchy solely from the couplings before taking $L$ large
  ([`Schedule.small_drive`](../Chiral/SmallDrive.lean#L29),
  [`Schedule.Plan.full_drive`](../Chiral/FullDrive.lean#L55)) yields
  [`Claim.slow_gap`](../Chiral/SlowTheorem.lean#L24): a single side threshold
  gives the uniform gap $\ge \mathcal{M}/2$ and relative fourth-gap bound
  simultaneously for **every** slowly varying spatial profile $0 \le s_p \le 1$
  with $L |s_p - s_q| \le 64 \, d(p, q)$.

## 4. Exponential band estimates and continuous quasi-local transport

Feeding the spatial gap into the two-stage transport reduction
([`Thermal.Drive.reduce`](../Chiral/DriveBand.lean#L39)) establishes the
exponential three-state splitting $E_3 - E_1 \le C K L^2 e^{-a L}$, local
indistinguishability on balls of radius $\lfloor L/32 \rfloor$, and exponential
decay of connected spin correlations for arbitrary mixed band states
(`Chiral/FieldBand.lean`, `Chiral/DecayScale.lean`). Along the uniform homotopy
$M(t) = \mathrm{rampH}(t \mathbf{1})$, combining short-segment transport
bounds with mesh refinement and compactness constructs a continuous unitary path $A(t)$ satisfying
[`Continuation.Follows`](../Challenge.lean#L336) (`Chiral/Follows.lean`,
`Chiral/FieldTransport.lean`), with two-sided super-polynomial locality bounds
at every inverse power $n \in \mathbb{N}$. The same estimates extend uniformly
to all spatially stopped paths $\min(s_p, t)$ in
[`Chiral/SpatialPhase.lean`](../Chiral/SpatialPhase.lean) and
[`Chiral/SpatialResults.lean`](../Chiral/SpatialResults.lean).

## 5. Transported Majorana CAR algebra, Berry curvature, and Ising fusion

- **Bulk covariance, Wick limits, and infinite-plane CAR.**
  Transporting the microscopic Pauli string legs `stringLeg` (`Challenge.lean#L258`)
  by $A(t)$ produces three orthogonal rank-1 band states (`Effective.triplet`)
  carrying distinct nonperiodic boundary twists whose two-point covariance
  converges in the large-torus limit (`BulkLimit`) to the planar Fourier
  coefficients of the smooth rank-1 occupied Bloch projector $P_-(k_1, k_2)$
  (`occupied x y m`). All finite even words obey the quasi-free Wick expansion
  (`WickLimit`, `FullWick`), and on any cyclic periodic spin representation the
  limiting legs generate the even Majorana CAR algebra with odd generators on
  the doubled Hilbert space ([`BulkCAR.spinCAR`](../Chiral/WholeCAR.lean#L28)).
- **Independent oriented degree and Berry curvature integral.**
  [`Bloch.regular_value`](../Chiral/Chern.lean#L79) and
  [`Bloch.chern_value`](../Chiral/Chern.lean#L96) prove that the north-pole
  preimage of $P_-$ is a single regular point whose Jacobian sign equals
  $\nu = \mathrm{sgn}(m)$, giving $\mathrm{deg}(P_-) = \nu$. Independently,
  `Chiral/BerryStokes.lean` and
  [`Berry.integral_degree`](../Chiral/BerryChern.lean#L82) evaluate the
  curvature integral over $(-\pi, \pi]^2$ and prove
  $\mathrm{berry}(P_-) = \mathrm{chern}(P_-) = \nu$. Moreover,
  [`Claim.Phase.readout`](../Chiral/TriadPhase.lean#L26) shows that a
  fixed-radius truncation of the transported three-spin sum at cell $0$ detects
  $\nu$ uniformly across all band states.
- **Ising fusion and crossing on strip operators.**
  Transporting the reference winding operators in both torus directions
  (`Chiral/RibbonBand.lean`,
  [`Ribbon.Loops.fusion`](../Chiral/RibbonTheorem.lean#L35)) constructs
  Hermitian band operators $F_a, S_a$ obeying the Ising fusion and crossing
  algebra $F_a^2 = P$, $F_a S_a = S_a F_a = S_a$, $S_a^2 = P + F_a$, and
  $F_a S_{\neg a} = -S_{\neg a} F_a \ne 0$, each realized by a Hermitian
  representative $V$ ($V P = P V = F_a$ or $S_a$) approximated in operator
  norm to every inverse power of $L$ by a Hermitian operator $Y$ ($\|Y\| \le 1$
  or $\le \sqrt{2}$) supported on a strip of half-width
  $5\lfloor \sqrt{L} \rfloor + 2$ normal to direction $a$.

## 6. Infinite-plane GNS generator, spectroscopy, and boundary corollaries

- **Periodic limit, self-adjoint GNS generator, and structure factors.**
  Combining the uniform slow-profile gap, reference-state agreement, paired-mesh
  finite-size comparisons (`Chiral/RootedTests.lean`, `Chiral/PairedMesh.lean`),
  and local indistinguishability implies convergence of every local spin
  expression along all band states and centers to a common periodic state
  (`Chiral/PhysicalLimit.lean`). Using local commutator
  estimates and factorial analytic-vector bounds (`Chiral/VectorEstimates.lean`,
  `Chiral/AnalyticOperator.lean`),
  [`GNS.selfAdjoint`](../Chiral/PeriodicGenerator.lean#L34) and
  [`GNS.gap`](../Chiral/PeriodicGenerator.lean#L52) construct the self-adjoint
  GNS Hamiltonian with unique zero-energy vacuum, quadratic-form gap $\ge \mathcal{M}/2$,
  and two-sided resolvent on $\{z \ne 0 : \mathrm{Re}\, z < \mathcal{M}/2\}$.
  [`Claim.Phase.upper_plane`](../Chiral/FourthPlane.lean#L52) sharpens the
  GNS gap lower bound to $D_* = \limsup_{L\text{ even}}(E_4 - E_3)$, and
  [`Claim.Phase.structure_factors`](../Chiral/MomentumBound.lean#L28) proves
  uniform convergence of finite-volume connected Fourier sums to continuous
  static structure factors $S_{X, Y}(k)$ obeying
  $0 \le S_{X^\dagger, X}(k)$ and
  $D_* S_{X^\dagger, X}(k) \le S_{X^\dagger, \partial X}(k)$.
- **Differential spectroscopy, mirror twins, axis symmetry, and boundary regimes.**
  Shifting $\kappa \mapsto \kappa \pm 27 K q^3$ moves the signed mass outside
  the cancellation zone so both sides lie in `Claim.Mixed`, yielding the
  contrast estimate $|D_n - 4 K S_X z| \le A K q^{4-\eta}$ even at $z = 0$
  ([`Claim.spectroscopy`](../Solution.lean#L82),
  [`Claim.Mixed.resolved`](../Chiral/SignalReadout.lean#L27)). Reversing $h_y$
  and $\kappa$ transposes the Hamiltonian matrix (`Chiral/FieldMirror.lean`),
  producing isospectral opposite-chirality twins resolved by a single positive
  bias under the pure-magnetic hypotheses ([`Claim.isospectral`](../Solution.lean#L181),
  [`Claim.single_bias`](../Solution.lean#L190)). Simultaneously permuting both
  the Kitaev couplings and the magnetic field preserves the full microscopic
  spectrum (`Chiral/AxisHamiltonian.lean`), from which
  [`Claim.axis_symmetry`](../Solution.lean#L199) deduces exact $S_3$ invariance
  of $S_X$ and $g(X)$ on normalized exchanges $X \in W_\rho$ directly from
  physical fourth-gap asymptotics (with uniqueness on normalized exchanges in
  [`Claim.unique_coefficient`](../Solution.lean#L99));
  [`Claim.open_window`](../Solution.lean#L206) extracts a uniform open window
  where $611.688 < g(X) < 612.266$ and $6357.8 < 4 S_X g(X) < 6362.8$.
  Finally, diagonalizing across fixed exponents in
  [`Chiral/BoundaryResults.lean`](../Chiral/BoundaryResults.lean) proves
  [`Claim.near_fourth`](../Solution.lean#L219), while
  [`Claim.compact_directions`](../Solution.lean#L226) upgrades directional
  bounds to compact subsets off the coordinate planes.
