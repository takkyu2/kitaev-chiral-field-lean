# Module Inventory

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Verification](Verification.md)

This inventory lists every Lean source file (`1087` files total:
`Challenge.lean`, `Solution.lean`, `scripts/Axioms.lean`, `scripts/Interface.lean`,
and `1083` modules in `Chiral/`) together with the verification scripts
in `scripts/`. Summaries are taken directly from each file's module header.

## Entry points and verification scripts

| File | Lines | Summary |
| --- | ---: | --- |
| [`Challenge.lean`](../Challenge.lean) | 746 | Theorem I for the spin-1/2 honeycomb model |
| [`Solution.lean`](../Solution.lean) | 233 | The microscopic weak-field chiral phase |
| [`scripts/Axioms.lean`](../scripts/Axioms.lean) | 98 | Audit the public theorem and the main joints of the proof. |
| [`scripts/Interface.lean`](../scripts/Interface.lean) | 149 | Preflight of the public interfaces using the Lake comparison functions |
| [`scripts/check.py`](../scripts/check.py) | 288 | One deterministic pass over the project, its two Lean interfaces and its witnesses, |
| [`scripts/compare.sh`](../scripts/compare.sh) | 43 | Shell verification harness. |
| [`scripts/find_quadrature.py`](../scripts/find_quadrature.py) | 83 | Find a 14-node rational witness. Lean proves its validity from scratch. |
| [`scripts/jacobi_bath.py`](../scripts/jacobi_bath.py) | 101 | Rational proposals for the cyclic spin channels from the verified radial data. |
| [`scripts/odd_moments.py`](../scripts/odd_moments.py) | 70 | Generate the high-order seed pair and the downward moment certificate. |
| [`scripts/record_compare.py`](../scripts/record_compare.py) | 130 | Time one comparison on Linux, keeping the kernel transcripts separate from timings. |
| [`scripts/registry.py`](../scripts/registry.py) | 92 | Run the installed PalomarSubmission source checks on the verified project inputs. |
| [`scripts/spoke_check.py`](../scripts/spoke_check.py) | 137 | Deterministic integer audit of the aligned star, independent of Lean's sparse tries. |
| [`scripts/spoke_search.py`](../scripts/spoke_search.py) | 100 | Optional search for four trial vectors. Verification uses only the stored integers. |
| [`scripts/trial_search.py`](../scripts/trial_search.py) | 231 | Generate small trial columns, with exact action including leakage for diagnostics. |
| [`scripts/verify.sh`](../scripts/verify.sh) | 16 | Shell verification harness. |
| [`scripts/witnesses.py`](../scripts/witnesses.py) | 60 | Reconstruct the integer witnesses, once per family, using the standard library. |

## `Chiral/` proof library (1083 modules)

| Module | Lines | Summary |
| --- | ---: | --- |
| [`Chiral/AbsoluteSpectrum.lean`](../Chiral/AbsoluteSpectrum.lean) | 58 | The spectral calculus of the absolute energy on any flat torus |
| [`Chiral/AddProtected.lean`](../Chiral/AddProtected.lean) | 73 | Updating the relative bound after summing a layer of spin corrections |
| [`Chiral/AdjustedLocal.lean`](../Chiral/AdjustedLocal.lean) | 89 | Local bound on the full averaged source, including pieces killed by the flux projection |
| [`Chiral/AffineLevels.lean`](../Chiral/AffineLevels.lean) | 60 | Two-sided affine comparisons for ordered physical energies |
| [`Chiral/Agreement.lean`](../Chiral/Agreement.lean) | 83 | Agreement of the spin-induced hopping matrices away from the cuts |
| [`Chiral/AllPockets.lean`](../Chiral/AllPockets.lean) | 65 | Putting together the two cones and the two sublattices |
| [`Chiral/AllSoft.lean`](../Chiral/AllSoft.lean) | 80 | One local spin approximation for all low energy columns |
| [`Chiral/AnalyticOperator.lean`](../Chiral/AnalyticOperator.lean) | 65 | Essential self-adjointness as an equality of partially defined operators |
| [`Chiral/AnalyticSteps.lean`](../Chiral/AnalyticSteps.lean) | 84 | Short Euler products on vectors with a uniform factorial radius |
| [`Chiral/AnchorModel.lean`](../Chiral/AnchorModel.lean) | 76 | A common comparison interaction with vanishing soft tests |
| [`Chiral/AnchorTest.lean`](../Chiral/AnchorTest.lean) | 66 | Finite clipped nodal price, uniformly in every slow spatial profile |
| [`Chiral/AnchorWave.lean`](../Chiral/AnchorWave.lean) | 71 | Fourier normalization at arbitrary centers and signed displacements |
| [`Chiral/Angular.lean`](../Chiral/Angular.lean) | 107 | Angular derivatives of the negative spectral projector at a regular value |
| [`Chiral/AngularError.lean`](../Chiral/AngularError.lean) | 70 | Two-sided error transfer for angular trial Gram matrices |
| [`Chiral/AreaSum.lean`](../Chiral/AreaSum.lean) | 64 | A uniform cost of the exponential tail on a two-dimensional torus |
| [`Chiral/Arms.lean`](../Chiral/Arms.lean) | 102 | Sum of Pauli commutators at the two endpoints of a bond |
| [`Chiral/Average.lean`](../Chiral/Average.lean) | 103 | Integrating the comparison back to the original torus |
| [`Chiral/AwayRows.lean`](../Chiral/AwayRows.lean) | 92 | Exact exterior transport of high-mode nullspaces and localized comparison |
| [`Chiral/AxisAction.lean`](../Chiral/AxisAction.lean) | 74 | Reindex the lattice and apply the onsite factors |
| [`Chiral/AxisAdjust.lean`](../Chiral/AxisAdjust.lean) | 62 | Removing the Pauli sign from the transpose |
| [`Chiral/AxisBonds.lean`](../Chiral/AxisBonds.lean) | 63 | Kitaev and Heisenberg exchanges under a change of axes |
| [`Chiral/AxisCycle.lean`](../Chiral/AxisCycle.lean) | 60 | The cyclic three-spin term under the same axis transposition |
| [`Chiral/AxisGeometry.lean`](../Chiral/AxisGeometry.lean) | 69 | Heron identity in the normalization of the two Dirac nodes |
| [`Chiral/AxisGlobal.lean`](../Chiral/AxisGlobal.lean) | 71 | Intertwining the three Pauli matrices at every site |
| [`Chiral/AxisGrid.lean`](../Chiral/AxisGrid.lean) | 78 | Permuting the three bond directions on the original periodic lattice |
| [`Chiral/AxisHamiltonian.lean`](../Chiral/AxisHamiltonian.lean) | 64 | All spin spectra are independent of the labelling of the three bond axes |
| [`Chiral/AxisKet.lean`](../Chiral/AxisKet.lean) | 55 | Site permutations act on the computational basis |
| [`Chiral/AxisLocal.lean`](../Chiral/AxisLocal.lean) | 78 | The onsite factors of the axis transposition |
| [`Chiral/AxisMass.lean`](../Chiral/AxisMass.lean) | 66 | Axis independence of the cubic response proved from the fourth levels |
| [`Chiral/BallCover.lean`](../Chiral/BallCover.lean) | 92 | A covering of a torus ball by a controlled number of smaller balls |
| [`Chiral/BallDecay.lean`](../Chiral/BallDecay.lean) | 67 | Connected correlations of arbitrary local spin operators in a mixed band state |
| [`Chiral/BallEnergy.lean`](../Chiral/BallEnergy.lean) | 65 | Energy commutators for arbitrary operators on cell balls |
| [`Chiral/BallFermi.lean`](../Chiral/BallFermi.lean) | 56 | Gaussian filtering with both local norms and radii retained |
| [`Chiral/BallFourier.lean`](../Chiral/BallFourier.lean) | 64 | Exponential moments and continuity of the static connected structure factor |
| [`Chiral/BallLimit.lean`](../Chiral/BallLimit.lean) | 53 | Passing the ball estimate to the entire cyclic spin representation |
| [`Chiral/BallMix.lean`](../Chiral/BallMix.lean) | 59 | Translation mixing and exponential clustering of plane spins |
| [`Chiral/BallParts.lean`](../Chiral/BallParts.lean) | 81 | Dyadic differences with a common endpoint on the torus |
| [`Chiral/BallPhase.lean`](../Chiral/BallPhase.lean) | 49 | Exponential clustering and uniform convergence for the physical phase |
| [`Chiral/BallReading.lean`](../Chiral/BallReading.lean) | 55 | Translation invariance and the limit of connected correlations |
| [`Chiral/BallSeries.lean`](../Chiral/BallSeries.lean) | 79 | A summable majorant for correlations of all translated words |
| [`Chiral/BallSpin.lean`](../Chiral/BallSpin.lean) | 73 | Uniform bulk correlation bounds for two cell balls |
| [`Chiral/BallTorus.lean`](../Chiral/BallTorus.lean) | 54 | Uniform bounds over all ordered bases, band states and local spin operators |
| [`Chiral/Band.lean`](../Chiral/Band.lean) | 121 | Identifying the physical low-energy band and its gap |
| [`Chiral/BandControl.lean`](../Chiral/BandControl.lean) | 65 | A relative estimate for the sum of dressed, filtered derivatives |
| [`Chiral/BandDissipation.lean`](../Chiral/BandDissipation.lean) | 53 | Local commutator energy in an arbitrary mixed state of the low band |
| [`Chiral/BandDressing.lean`](../Chiral/BandDressing.lean) | 66 | Ordered energies and the entire gapped band under an arbitrary unitary |
| [`Chiral/BandFilter.lean`](../Chiral/BandFilter.lean) | 81 | Exact spectral cutoff and vanishing on the three-state sector |
| [`Chiral/BandMoment.lean`](../Chiral/BandMoment.lean) | 100 | Exact short moments of the squared isotropic torus symbol |
| [`Chiral/BareGap.lean`](../Chiral/BareGap.lean) | 92 | Fourth-order comparison of the solvable gap and the bare leading mass |
| [`Chiral/BareInput.lean`](../Chiral/BareInput.lean) | 104 | Bare spin input and normalization in the absorbed exchange units |
| [`Chiral/BareMotion.lean`](../Chiral/BareMotion.lean) | 105 | Tracking the Dirac nodes and the reference mass after normalization |
| [`Chiral/BareSize.lean`](../Chiral/BareSize.lean) | 102 | Size and fourth-order mass shift for the spin parameters |
| [`Chiral/BathBasis.lean`](../Chiral/BathBasis.lean) | 101 | The verified three-term approximations and near-orthogonality |
| [`Chiral/BathChain.lean`](../Chiral/BathChain.lean) | 71 | Checks for Jacobi chains with a retained leakage row |
| [`Chiral/BathData.lean`](../Chiral/BathData.lean) | 84 | Two integer Jacobi proposals, checked in the kernel |
| [`Chiral/BathFrame.lean`](../Chiral/BathFrame.lean) | 117 | Finite CAR frame on the spin space, including both leakage modes |
| [`Chiral/BathGram.lean`](../Chiral/BathGram.lean) | 114 | Exact orthogonalization on every sufficiently large torus |
| [`Chiral/BathMoment.lean`](../Chiral/BathMoment.lean) | 107 | Certified moments of four cyclic measures, with missing nodes |
| [`Chiral/BathNorm.lean`](../Chiral/BathNorm.lean) | 132 | The weighted norm on a single cyclic channel |
| [`Chiral/BathNormalize.lean`](../Chiral/BathNormalize.lean) | 90 | Error of one step of Gram–Schmidt for the cyclic measure |
| [`Chiral/BathPhase.lean`](../Chiral/BathPhase.lean) | 66 | The phase and energy factors away from the zero frequencies |
| [`Chiral/BathPoly.lean`](../Chiral/BathPoly.lean) | 114 | Integer evaluation of polynomial Gram matrices |
| [`Chiral/BathPort.lean`](../Chiral/BathPort.lean) | 70 | One finite ladder for each physical edge |
| [`Chiral/BathProjection.lean`](../Chiral/BathProjection.lean) | 98 | Projection in the cyclic subspace with a quantitative error budget |
| [`Chiral/BathSize.lean`](../Chiral/BathSize.lean) | 94 | Norm bounds for multiplication by the energy and for the realized channels |
| [`Chiral/BathVacuum.lean`](../Chiral/BathVacuum.lean) | 90 | Annihilation of an arbitrary kinetic vacuum and counting the omitted grid modes |
| [`Chiral/Bell.lean`](../Chiral/Bell.lean) | 70 | The exact Gaussian multiplier and its normalization |
| [`Chiral/BellBound.lean`](../Chiral/BellBound.lean) | 45 | A dimension-free propagation estimate for Gaussian time filters |
| [`Chiral/BellDrift.lean`](../Chiral/BellDrift.lean) | 91 | Norm bounds on the Gaussian generator and its image under any linear test |
| [`Chiral/BellEdges.lean`](../Chiral/BellEdges.lean) | 78 | Separating frequencies across a three-state band |
| [`Chiral/BellGenerator.lean`](../Chiral/BellGenerator.lean) | 78 | Gaussian approximate continuation generator and the commutator identity |
| [`Chiral/BellLight.lean`](../Chiral/BellLight.lean) | 57 | Propagation bounds for either orientation of the frequency filter |
| [`Chiral/BellMap.lean`](../Chiral/BellMap.lean) | 76 | Gaussian averages of modulated real-time evolutions |
| [`Chiral/BellTail.lean`](../Chiral/BellTail.lean) | 82 | A one-sided frequency window and uniform control of the discarded tails |
| [`Chiral/BerryChern.lean`](../Chiral/BerryChern.lean) | 96 | Agreement between integrated projector curvature and the oriented north count |
| [`Chiral/BerryCurl.lean`](../Chiral/BerryCurl.lean) | 76 | The projector curvature is the exterior derivative in either chart |
| [`Chiral/BerryD.lean`](../Chiral/BerryD.lean) | 88 | Directional derivatives and symmetry of the two angular derivatives |
| [`Chiral/BerryEdge.lean`](../Chiral/BerryEdge.lean) | 90 | Computing the transition integral by a single-valued logarithm |
| [`Chiral/BerryMap.lean`](../Chiral/BerryMap.lean) | 119 | Two complementary charts for a smooth two-band projection |
| [`Chiral/BerryOccupied.lean`](../Chiral/BerryOccupied.lean) | 115 | Angular coordinates of the negative line of the honeycomb symbol |
| [`Chiral/BerryOverlap.lean`](../Chiral/BerryOverlap.lean) | 86 | On the overlap, the difference of the two connections is a phase derivative |
| [`Chiral/BerrySides.lean`](../Chiral/BerrySides.lean) | 109 | Zero and one turn of the hopping function on the two vertical sides |
| [`Chiral/BerryStokes.lean`](../Chiral/BerryStokes.lean) | 115 | Stokes formula for a cylinder with a periodic seam |
| [`Chiral/BerryTrace.lean`](../Chiral/BerryTrace.lean) | 100 | Trace formula for the angular Berry curvature |
| [`Chiral/Block.lean`](../Chiral/Block.lean) | 70 | Elimination of a scalar off-diagonal block without a choice of square root |
| [`Chiral/BlockParts.lean`](../Chiral/BlockParts.lean) | 72 | Equal-width interaction layers on a finite torus |
| [`Chiral/BlockWeight.lean`](../Chiral/BlockWeight.lean) | 67 | A polynomial weight measuring distance from an arbitrary initial ball |
| [`Chiral/BlurError.lean`](../Chiral/BlurError.lean) | 85 | Error of moving the slow amplitudes outside the averaging stencil |
| [`Chiral/BothSigns.lean`](../Chiral/BothSigns.lean) | 109 | The two chiralities on opposite sides of cubic cancellation |
| [`Chiral/BoundaryAllowance.lean`](../Chiral/BoundaryAllowance.lean) | 76 | The magnetic product clears the variable threshold for every fixed direction cutoff |
| [`Chiral/BoundaryAxes.lean`](../Chiral/BoundaryAxes.lean) | 60 | A fixed anisotropic sample inside the common weak-field region |
| [`Chiral/BoundaryBias.lean`](../Chiral/BoundaryBias.lean) | 68 | Both sides have positive bare bias and comparable perturbation size |
| [`Chiral/BoundaryErrors.lean`](../Chiral/BoundaryErrors.lean) | 53 | Two errors controlled by the same near-fourth-order threshold |
| [`Chiral/BoundaryExchange.lean`](../Chiral/BoundaryExchange.lean) | 77 | An exchange range between the three-quarter scale and all larger powers |
| [`Chiral/BoundaryFamily.lean`](../Chiral/BoundaryFamily.lean) | 72 | A microscopic family with nonzero exchange and both signs of near cancellation |
| [`Chiral/BoundaryLimits.lean`](../Chiral/BoundaryLimits.lean) | 74 | Ordered limits on the two microscopic families |
| [`Chiral/BoundaryMagnetic.lean`](../Chiral/BoundaryMagnetic.lean) | 80 | Uniform magnetic theorem with increasing relative Heisenberg strength |
| [`Chiral/BoundaryPhase.lean`](../Chiral/BoundaryPhase.lean) | 77 | Two chiral phases closer to cancellation than every fixed power below four |
| [`Chiral/BoundaryRatios.lean`](../Chiral/BoundaryRatios.lean) | 79 | The microscopic mass lies strictly between asymptotic regimes |
| [`Chiral/BoundaryReadout.lean`](../Chiral/BoundaryReadout.lean) | 75 | Simultaneous mixed phase and spectral readout under a variable power |
| [`Chiral/BoundaryResults.lean`](../Chiral/BoundaryResults.lean) | 37 | A common tolerance at variable exponents |
| [`Chiral/BoundaryScaling.lean`](../Chiral/BoundaryScaling.lean) | 56 | Behavior of the cancellation threshold under fixed changes of scale |
| [`Chiral/BracketBall.lean`](../Chiral/BracketBall.lean) | 88 | Pairing a ball with a whole layer of comparable radius |
| [`Chiral/BracketCost.lean`](../Chiral/BracketCost.lean) | 89 | A uniform bilinear bound with exactly one factor of the area |
| [`Chiral/BudgetMove.lean`](../Chiral/BudgetMove.lean) | 70 | Iteration of the propagation estimate with explicit margins |
| [`Chiral/BudgetRest.lean`](../Chiral/BudgetRest.lean) | 91 | The quadratic error in terms of the input strength alone |
| [`Chiral/BulkLine.lean`](../Chiral/BulkLine.lean) | 62 | A smooth rank-one bulk projector with a uniquely determined oriented degree |
| [`Chiral/BulkString.lean`](../Chiral/BulkString.lean) | 85 | Thermodynamic limit for each fixed pair, uniformly in all band states |
| [`Chiral/Bundle.lean`](../Chiral/Bundle.lean) | 107 | Two-band spectral calculus in a common orbital basis |
| [`Chiral/Bypass.lean`](../Chiral/Bypass.lean) | 113 | A continuous gapped path with one corrected Fourier mode |
| [`Chiral/Cancellation.lean`](../Chiral/Cancellation.lean) | 64 | Relative form bound for localized spin terms that annihilate low energies |
| [`Chiral/CappedBand.lean`](../Chiral/CappedBand.lean) | 52 | Width and clustering at every intermediate spatial profile |
| [`Chiral/CappedPath.lean`](../Chiral/CappedPath.lean) | 76 | Stop each cell at its own prescribed time |
| [`Chiral/Carry.lean`](../Chiral/Carry.lean) | 77 | Propagation of whole interaction sums through the integral remainders |
| [`Chiral/CarryWatch.lean`](../Chiral/CarryWatch.lean) | 78 | Controlling a product of noncommuting small unitaries without losing spatial orders |
| [`Chiral/CellBlur.lean`](../Chiral/CellBlur.lean) | 84 | Realizing the three-cell nodal average without changing the Hamiltonian |
| [`Chiral/CellExpr.lean`](../Chiral/CellExpr.lean) | 70 | The full microscopic cell as a spin expression on the plane |
| [`Chiral/CellPolynomial.lean`](../Chiral/CellPolynomial.lean) | 82 | Local Lipschitz estimates for microscopic polynomial paths |
| [`Chiral/CellSupport.lean`](../Chiral/CellSupport.lean) | 78 | Only finitely many cells contribute to each nested commutator |
| [`Chiral/Census.lean`](../Chiral/Census.lean) | 151 | Counting neighbourhoods of negative faces and summing dyadic errors |
| [`Chiral/Centered.lean`](../Chiral/Centered.lean) | 92 | Centering both sublattices at the endpoints of an arbitrary colored bond |
| [`Chiral/CentralSign.lean`](../Chiral/CentralSign.lean) | 87 | A sector stabilizer has one common Majorana sign on every interior pin |
| [`Chiral/ChainBand.lean`](../Chiral/ChainBand.lean) | 102 | Exact consistent transport on any finite set of interpolation times |
| [`Chiral/ChannelCAR.lean`](../Chiral/ChannelCAR.lean) | 104 | Disjoint cyclic channels with the exact spin pairing and energy |
| [`Chiral/ChannelMeasure.lean`](../Chiral/ChannelMeasure.lean) | 87 | The two signed cyclic measures of a spin bond |
| [`Chiral/ChannelRange.lean`](../Chiral/ChannelRange.lean) | 52 | The output of the narrow filter remains inside the reference interval |
| [`Chiral/Charge.lean`](../Chiral/Charge.lean) | 87 | Conservation of parity and sector under even rotations |
| [`Chiral/ChargeLine.lean`](../Chiral/ChargeLine.lean) | 108 | The three line projections of a dual edge |
| [`Chiral/ChargedCost.lean`](../Chiral/ChargedCost.lean) | 73 | A quadratic cost for any translated family of charged spin words |
| [`Chiral/ChartAverage.lean`](../Chiral/ChartAverage.lean) | 67 | Positive finite sections for absolutely summable plane kernels |
| [`Chiral/ChartLaws.lean`](../Chiral/ChartLaws.lean) | 93 | Finite functional calculus and comparison of different eigenbases |
| [`Chiral/ChartOverlap.lean`](../Chiral/ChartOverlap.lean) | 63 | The relative overlap of two growing squares at any fixed displacement |
| [`Chiral/ChartTranspose.lean`](../Chiral/ChartTranspose.lean) | 80 | Particle-hole symmetry for the cutoff and exact spectral identities |
| [`Chiral/Chern.lean`](../Chiral/Chern.lean) | 114 | Oriented north-pole count for the occupied two-band projector |
| [`Chiral/ChernReadout.lean`](../Chiral/ChernReadout.lean) | 77 | The bulk string data determine the projector and its degree |
| [`Chiral/ChoosePlan.lean`](../Chiral/ChoosePlan.lean) | 73 | Selection of a finite iteration for every admissible real error exponent |
| [`Chiral/Clamp.lean`](../Chiral/Clamp.lean) | 101 | Spectral restriction by a conserved spin projector |
| [`Chiral/CleanCancel.lean`](../Chiral/CleanCancel.lean) | 101 | All clean nonzero sectors are locally equivalent by exterior Pauli rotations |
| [`Chiral/CleanFaces.lean`](../Chiral/CleanFaces.lean) | 103 | Repair of all faces by an exterior spin unitary |
| [`Chiral/Clifford.lean`](../Chiral/Clifford.lean) | 165 | Positive quadratic forms and the even Clifford algebra |
| [`Chiral/CloseInterval.lean`](../Chiral/CloseInterval.lean) | 82 | Turning a norm-small final discrepancy into exact compression |
| [`Chiral/ClosePlan.lean`](../Chiral/ClosePlan.lean) | 72 | Closing the terminal interpolation for a finite sequence of exact eliminations |
| [`Chiral/ClosedSlice.lean`](../Chiral/ClosedSlice.lean) | 74 | Testing energy matches on either side of individual eigenstates |
| [`Chiral/Cluster.lean`](../Chiral/Cluster.lean) | 96 | Connected correlations of any mixed state supported in a gapped three-state band |
| [`Chiral/CoarseCost.lean`](../Chiral/CoarseCost.lean) | 47 | A bound on the transfer error with only scalar factors |
| [`Chiral/CoeffList.lean`](../Chiral/CoeffList.lean) | 92 | A small integer-polynomial checker for a Stieltjes bound |
| [`Chiral/Coefficients.lean`](../Chiral/Coefficients.lean) | 74 | The two compressed coefficients and all intermediate energies |
| [`Chiral/Collect.lean`](../Chiral/Collect.lean) | 86 | Summing the localized differences at every center |
| [`Chiral/Column.lean`](../Chiral/Column.lean) | 131 | Sparse integer columns on an ordered fermionic basis |
| [`Chiral/ColumnBound.lean`](../Chiral/ColumnBound.lean) | 70 | Uniform operator bounds for normalized columns |
| [`Chiral/ColumnCAR.lean`](../Chiral/ColumnCAR.lean) | 102 | Signed mode insertions and removals on the physical vacuum |
| [`Chiral/ColumnCheck.lean`](../Chiral/ColumnCheck.lean) | 67 | Integer checks of the two residuals and of the three Gram entries |
| [`Chiral/ColumnDistance.lean`](../Chiral/ColumnDistance.lean) | 76 | Operator representatives for errors on the right support of a density matrix |
| [`Chiral/ColumnFlow.lean`](../Chiral/ColumnFlow.lean) | 70 | Volume-independent error for the many-fermion kinetic action |
| [`Chiral/ColumnGram.lean`](../Chiral/ColumnGram.lean) | 100 | Exact integer Gram calculations in a possibly degenerate spin vacuum |
| [`Chiral/ColumnKet.lean`](../Chiral/ColumnKet.lean) | 79 | Denominators of the trial vectors and of the sparse kinetic action |
| [`Chiral/ColumnMap.lean`](../Chiral/ColumnMap.lean) | 85 | Realization of integer columns by spin operators |
| [`Chiral/ColumnNorm.lean`](../Chiral/ColumnNorm.lean) | 84 | Bounds for column operators and their commutators |
| [`Chiral/ColumnOrder.lean`](../Chiral/ColumnOrder.lean) | 90 | Ordering invariants for sparse column addition |
| [`Chiral/ColumnPorts.lean`](../Chiral/ColumnPorts.lean) | 61 | The two endpoint insertions on the column space |
| [`Chiral/ColumnResidual.lean`](../Chiral/ColumnResidual.lean) | 98 | Spin-vacuum bounds for the exact integer residuals |
| [`Chiral/ColumnStrict.lean`](../Chiral/ColumnStrict.lean) | 96 | Creation, annihilation and one leakage step preserve validity |
| [`Chiral/ColumnsData.lean`](../Chiral/ColumnsData.lean) | 998 | A pair of trial columns, with 429 and 471 nonzero entries |
| [`Chiral/CommGrowth.lean`](../Chiral/CommGrowth.lean) | 97 | Propagation of commutators in a weighted supremum norm |
| [`Chiral/CommIterates.lean`](../Chiral/CommIterates.lean) | 84 | Volume-independent factorial estimate for repeated spin commutators |
| [`Chiral/CommonArm.lean`](../Chiral/CommonArm.lean) | 85 | Three edge directions in a common positive-energy basis |
| [`Chiral/CompactField.lean`](../Chiral/CompactField.lean) | 59 | A common cutoff and the limsup in Theorem I for compact sets of directions |
| [`Chiral/CompactFlow.lean`](../Chiral/CompactFlow.lean) | 102 | A single unitary family on the entire compact time interval |
| [`Chiral/CompactSector.lean`](../Chiral/CompactSector.lean) | 53 | A common angular bound on every compact set of admissible directions |
| [`Chiral/Comparison.lean`](../Chiral/Comparison.lean) | 109 | Norm control of a vacuum comparison by a local covariance block |
| [`Chiral/Compression.lean`](../Chiral/Compression.lean) | 164 | Compression of the full exchange and field perturbations |
| [`Chiral/Concentration.lean`](../Chiral/Concentration.lean) | 131 | Uniform quadratic suppression at the two Dirac nodes |
| [`Chiral/Cone.lean`](../Chiral/Cone.lean) | 121 | Uniform Dirac geometry in a closed neighbourhood of the isotropic point |
| [`Chiral/ConeColumns.lean`](../Chiral/ConeColumns.lean) | 64 | The four tests on the input ball |
| [`Chiral/ConeDensity.lean`](../Chiral/ConeDensity.lean) | 47 | A uniform bound on the fraction of low-energy states |
| [`Chiral/ConeMotion.lean`](../Chiral/ConeMotion.lean) | 84 | A uniform displacement bound at the ordered Dirac points |
| [`Chiral/ConePrice.lean`](../Chiral/ConePrice.lean) | 77 | Loss of two powers or three powers of the energy on a short ball |
| [`Chiral/ConeRows.lean`](../Chiral/ConeRows.lean) | 67 | The four output packets and their size from the cone count |
| [`Chiral/ConeSpin.lean`](../Chiral/ConeSpin.lean) | 67 | Uniform second and fourth order spin costs on the original torus |
| [`Chiral/ConeWalk.lean`](../Chiral/ConeWalk.lean) | 99 | Contractive truncation at successive radii, with additive errors |
| [`Chiral/ConeWeight.lean`](../Chiral/ConeWeight.lean) | 69 | Uniform spectral weights in a small disk on any translated momentum grid |
| [`Chiral/Confinement.lean`](../Chiral/Confinement.lean) | 84 | A variational bound at zero bare chirality and a fixed flux barrier |
| [`Chiral/Conjugation.lean`](../Chiral/Conjugation.lean) | 61 | Microscopic conjugation with the fourth-order integrals retained |
| [`Chiral/Copies.lean`](../Chiral/Copies.lean) | 89 | Norm-preserving doubled spin representation and its two vacuum equations |
| [`Chiral/CornerNorm.lean`](../Chiral/CornerNorm.lean) | 81 | Isometric embeddings in a graded and a tensor-product corner |
| [`Chiral/Count.lean`](../Chiral/Count.lean) | 150 | Integer spectrum of the physical excitation count |
| [`Chiral/CoupleEnergy.lean`](../Chiral/CoupleEnergy.lean) | 63 | Vacuum equation on the second copy and sector support after both rotations |
| [`Chiral/Coupled.lean`](../Chiral/Coupled.lean) | 100 | The full field and Heisenberg couplings in shifted exchange units |
| [`Chiral/CouplingOrder.lean`](../Chiral/CouplingOrder.lean) | 77 | Tracking the microscopic coupling separately from radii and volume |
| [`Chiral/CovMotion.lean`](../Chiral/CovMotion.lean) | 94 | A uniform linear modulus for covariances on sufficiently fine tori |
| [`Chiral/CovVacuum.lean`](../Chiral/CovVacuum.lean) | 82 | A projector covariance forces the exact vacuum equation for the spin strings |
| [`Chiral/Covariance.lean`](../Chiral/Covariance.lean) | 120 | Comparison of the actual covariance entries after changing the physical sector |
| [`Chiral/Cover.lean`](../Chiral/Cover.lean) | 74 | Summable nested families of occupation tests on the torus |
| [`Chiral/Cropped.lean`](../Chiral/Cropped.lean) | 106 | Two compact interior approximations to the same channel |
| [`Chiral/CroppedCentral.lean`](../Chiral/CroppedCentral.lean) | 74 | A cropped rotation is exactly invariant under exterior sector stabilizers |
| [`Chiral/Crossing.lean`](../Chiral/Crossing.lean) | 108 | The unique possible crossing on the anisotropic interpolation |
| [`Chiral/Cube.lean`](../Chiral/Cube.lean) | 234 | Third mixed differences without truncating the Hilbert space or the resolvents |
| [`Chiral/CubicBand.lean`](../Chiral/CubicBand.lean) | 95 | Two-sided certification of the angular response using three Gram bounds |
| [`Chiral/CubicPeriodic.lean`](../Chiral/CubicPeriodic.lean) | 59 | A positive two-sided certificate for the physical periodic cubic coefficient |
| [`Chiral/CutForm.lean`](../Chiral/CutForm.lean) | 79 | The physical signed arm is exactly a one-entry change of the hopping |
| [`Chiral/CutoffMap.lean`](../Chiral/CutoffMap.lean) | 91 | Contractive localization as a continuous linear map |
| [`Chiral/CyclicSpin.lean`](../Chiral/CyclicSpin.lean) | 67 | Norm control in any cyclic spin representation of the periodic state |
| [`Chiral/DecayScale.lean`](../Chiral/DecayScale.lean) | 78 | Common bounds for physical bandwidth, local operators and connected correlations |
| [`Chiral/Deficiency.lean`](../Chiral/Deficiency.lean) | 64 | No deficiency vectors from a uniform radius of analytic vectors |
| [`Chiral/Denominator.lean`](../Chiral/Denominator.lean) | 89 | The exact spin energy denominator for the uniform field |
| [`Chiral/DiagonalChoice.lean`](../Chiral/DiagonalChoice.lean) | 75 | A monotone choice of the exponent before taking large volumes |
| [`Chiral/DiracModes.lean`](../Chiral/DiracModes.lean) | 88 | Massless periodic spin states at every admissible Dirac momentum |
| [`Chiral/DiracWave.lean`](../Chiral/DiracWave.lean) | 86 | A null plane wave intertwines the two real-space hopping forms |
| [`Chiral/Disjoint.lean`](../Chiral/Disjoint.lean) | 76 | Disjoint support directly from the microscopic Pauli generators |
| [`Chiral/DiskLayers.lean`](../Chiral/DiskLayers.lean) | 126 | Integrating a truncated reciprocal energy using the two-cone count |
| [`Chiral/DiskRows.lean`](../Chiral/DiskRows.lean) | 80 | A local density bound controls every commutator on the doubled space |
| [`Chiral/DistantRow.lean`](../Chiral/DistantRow.lean) | 66 | Selecting one low row which interferes little with any specified set |
| [`Chiral/DoubleCut.lean`](../Chiral/DoubleCut.lean) | 94 | Two-sided form bounds from discarded columns |
| [`Chiral/DriftCross.lean`](../Chiral/DriftCross.lean) | 64 | The leakage of a smooth spectral multiplier through the top edge |
| [`Chiral/DriftSum.lean`](../Chiral/DriftSum.lean) | 76 | Cut each generator at a radius independent of the path subdivision |
| [`Chiral/Drive.lean`](../Chiral/Drive.lean) | 82 | The physical spin path with the field and off-colour exchange at first order |
| [`Chiral/DriveAnchor.lean`](../Chiral/DriveAnchor.lean) | 89 | The Hermitian source seen by each step of the gap iteration |
| [`Chiral/DriveBand.lean`](../Chiral/DriveBand.lean) | 70 | Reduction of the spin band, width, local indistinguishability and clustering to the slow gap |
| [`Chiral/DriveClock.lean`](../Chiral/DriveClock.lean) | 81 | A common time mesh and explicit diagonalization choice |
| [`Chiral/DriveFirst.lean`](../Chiral/DriveFirst.lean) | 72 | Exact reindexing with the original spatial drive |
| [`Chiral/DriveMesh.lean`](../Chiral/DriveMesh.lean) | 81 | The microscopic drive supplies a uniform mesh of local generators |
| [`Chiral/DriveNormal.lean`](../Chiral/DriveNormal.lean) | 98 | Unitary equivalence to the three interactions used by the spectral iteration |
| [`Chiral/DriveTail.lean`](../Chiral/DriveTail.lean) | 94 | Exactly fourth order Duhamel remainder for the full spatial drive |
| [`Chiral/DriveTerms.lean`](../Chiral/DriveTerms.lean) | 86 | Polynomial time differences and transfer of the spin drive |
| [`Chiral/Dual.lean`](../Chiral/Dual.lean) | 138 | Two physical strings that independently flip the torus holonomies |
| [`Chiral/Duhamel.lean`](../Chiral/Duhamel.lean) | 104 | Unitary conjugation and an exact integral remainder |
| [`Chiral/Duo.lean`](../Chiral/Duo.lean) | 106 | Paired volume limits and transfer through arbitrary bounded tests |
| [`Chiral/DuoBall.lean`](../Chiral/DuoBall.lean) | 111 | Fixed neighborhoods of arbitrary centers on growing tori |
| [`Chiral/DuoClose.lean`](../Chiral/DuoClose.lean) | 70 | Uniform approximation at large volumes |
| [`Chiral/DuoFilter.lean`](../Chiral/DuoFilter.lean) | 62 | Generator transfer at a fixed nonzero filter scale |
| [`Chiral/DuoIntegral.lean`](../Chiral/DuoIntegral.lean) | 66 | Passing paired spin limits through dominated time integrals |
| [`Chiral/DuoMotion.lean`](../Chiral/DuoMotion.lean) | 91 | Volume independence of microscopic Heisenberg evolution |
| [`Chiral/DuoPicard.lean`](../Chiral/DuoPicard.lean) | 111 | Fixed-depth iteration of the time-ordered integral equation |
| [`Chiral/DuoProduct.lean`](../Chiral/DuoProduct.lean) | 91 | Bounded linear maps, products and sums on paired volumes |
| [`Chiral/DuoRotation.lean`](../Chiral/DuoRotation.lean) | 76 | Uniform Taylor approximation for bounded skew generators |
| [`Chiral/DuoStar.lean`](../Chiral/DuoStar.lean) | 64 | Adjoint stability of paired spin tests |
| [`Chiral/DuoSum.lean`](../Chiral/DuoSum.lean) | 82 | Variable-length normalized sums along the same two-volume time mesh |
| [`Chiral/Dyadic.lean`](../Chiral/Dyadic.lean) | 107 | Comparison of unitary-twisted Hermitian pencils by dyadic factorization |
| [`Chiral/DyadicMask.lean`](../Chiral/DyadicMask.lean) | 95 | Polynomial tails for a one-sided smooth frequency plateau |
| [`Chiral/Dynamics.lean`](../Chiral/Dynamics.lean) | 75 | Time evolution on degenerate spectral blocks |
| [`Chiral/Echo.lean`](../Chiral/Echo.lean) | 102 | Conjugate matrix elements tested on plane spin products |
| [`Chiral/EchoBond.lean`](../Chiral/EchoBond.lean) | 101 | A single spin sees three adjacent bonds in the time derivative |
| [`Chiral/EchoFilter.lean`](../Chiral/EchoFilter.lean) | 82 | Time reversal and the plane limit for both microscopic filters |
| [`Chiral/EchoIntegral.lean`](../Chiral/EchoIntegral.lean) | 89 | Dominated integration of bounded plane tests |
| [`Chiral/EchoJet.lean`](../Chiral/EchoJet.lean) | 76 | The local response as a bounded probe with sublattice time reversal |
| [`Chiral/EchoJump.lean`](../Chiral/EchoJump.lean) | 104 | Uniform Pauli degree bounds for iterated commutators |
| [`Chiral/EchoMove.lean`](../Chiral/EchoMove.lean) | 85 | Passing to any fixed time by composing uniform short steps |
| [`Chiral/EchoProcess.lean`](../Chiral/EchoProcess.lean) | 98 | Stability under bounded linear maps determined on Pauli products |
| [`Chiral/EchoTaylor.lean`](../Chiral/EchoTaylor.lean) | 93 | Uniform short-time Pauli approximation with explicit remainder |
| [`Chiral/EchoTree.lean`](../Chiral/EchoTree.lean) | 88 | Tracking the total coefficient norm and degree of a spin polynomial |
| [`Chiral/EchoWave.lean`](../Chiral/EchoWave.lean) | 57 | Real even window and reflection of the time primitive |
| [`Chiral/EchoWindow.lean`](../Chiral/EchoWindow.lean) | 78 | Common limit after integration against a scaled Schwartz kernel |
| [`Chiral/EdgeUpdate.lean`](../Chiral/EdgeUpdate.lean) | 67 | A signed pair of rank-one updates to an invertible matrix |
| [`Chiral/Eliminate.lean`](../Chiral/Eliminate.lean) | 77 | An exact low-energy equation with an uncompressed remainder |
| [`Chiral/Energy.lean`](../Chiral/Energy.lean) | 94 | Relating the zero-field trace energy to singular values |
| [`Chiral/EnergyDensity.lean`](../Chiral/EnergyDensity.lean) | 78 | An explicit energy-density lower bound for simultaneous fields and exchange |
| [`Chiral/EnergyScale.lean`](../Chiral/EnergyScale.lean) | 60 | Summable moment errors from the cubic dependence on the frequency |
| [`Chiral/Enlarge.lean`](../Chiral/Enlarge.lean) | 89 | Nested occupation tests without a gap in the compressed one-particle spectrum |
| [`Chiral/EnterPlan.lean`](../Chiral/EnterPlan.lean) | 89 | From the microscopic normal form to the last step |
| [`Chiral/EntranceBounds.lean`](../Chiral/EntranceBounds.lean) | 81 | Simultaneous bounds for the microscopic inputs at the first scale |
| [`Chiral/EntrancePrice.lean`](../Chiral/EntrancePrice.lean) | 87 | Paying for the finite anchor test with a fixed amount of exponent slack |
| [`Chiral/Envelope.lean`](../Chiral/Envelope.lean) | 106 | A spin localization bound at a prescribed length and order |
| [`Chiral/Errors.lean`](../Chiral/Errors.lean) | 101 | Finite-volume vacuum comparison with boundary twists and a mass term |
| [`Chiral/EulerEnergy.lean`](../Chiral/EulerEnergy.lean) | 69 | Energy increase of skew Euler steps is quadratic |
| [`Chiral/EvenBounds.lean`](../Chiral/EvenBounds.lean) | 91 | All local moments of the homogeneous even corrections |
| [`Chiral/EvenEnergy.lean`](../Chiral/EvenEnergy.lean) | 75 | Even columns and division by powers of the physical Hamiltonian |
| [`Chiral/EvenParity.lean`](../Chiral/EvenParity.lean) | 114 | Time reversal and Hermiticity of the exchange corrections |
| [`Chiral/EvenShape.lean`](../Chiral/EvenShape.lean) | 88 | The second and third order time-even local interactions |
| [`Chiral/EvenSpin.lean`](../Chiral/EvenSpin.lean) | 64 | Applying the physical low-energy cancellation to an even column |
| [`Chiral/EvenSplit.lean`](../Chiral/EvenSplit.lean) | 80 | Complete decomposition of the cubic term at a fixed anchor |
| [`Chiral/EvenSupport.lean`](../Chiral/EvenSupport.lean) | 78 | Testing even Clifford rotations on a restricted family of generators |
| [`Chiral/EvenWaves.lean`](../Chiral/EvenWaves.lean) | 69 | Implementing the two local derivatives by physical even operators |
| [`Chiral/ExactRelative.lean`](../Chiral/ExactRelative.lean) | 64 | A pure relative form bound with respect to the actual finite-volume ground energy |
| [`Chiral/ExactStep.lean`](../Chiral/ExactStep.lean) | 74 | Exact inversion of frequencies across the three-state gap |
| [`Chiral/Exchange.lean`](../Chiral/Exchange.lean) | 77 | Exchanging the two vacuum equations at a quarter turn |
| [`Chiral/ExchangeColumns.lean`](../Chiral/ExchangeColumns.lean) | 72 | Comparison of norm columns before and after a soft rotation followed by exchange |
| [`Chiral/ExchangePower.lean`](../Chiral/ExchangePower.lean) | 122 | Exchange amplitudes bounded by fractional powers of the field |
| [`Chiral/ExchangeRays.lean`](../Chiral/ExchangeRays.lean) | 69 | Saturating the exchange bound on a fixed magnetic ray |
| [`Chiral/ExchangeSaturation.lean`](../Chiral/ExchangeSaturation.lean) | 67 | An explicit family with exchange larger than every fixed power above 3/4 |
| [`Chiral/Excitation.lean`](../Chiral/Excitation.lean) | 110 | One excitation at any spectral value of the Majorana magnitude |
| [`Chiral/ExpMoment.lean`](../Chiral/ExpMoment.lean) | 68 | Exponential square-root comparison against a gapped reference |
| [`Chiral/ExpectBound.lean`](../Chiral/ExpectBound.lean) | 66 | Two-sided low-column estimates, including columns without a physical vacuum |
| [`Chiral/Expectation.lean`](../Chiral/Expectation.lean) | 86 | Compression by a stationary second vacuum |
| [`Chiral/Explicit.lean`](../Chiral/Explicit.lean) | 119 | Physical three-state band for explicit chirality with anisotropic exchange |
| [`Chiral/ExprLimit.lean`](../Chiral/ExprLimit.lean) | 91 | All finite spin expressions and the periodic state |
| [`Chiral/ExteriorGauge.lean`](../Chiral/ExteriorGauge.lean) | 99 | One-particle action of the exterior rotation |
| [`Chiral/ExteriorPair.lean`](../Chiral/ExteriorPair.lean) | 86 | Transport flux along paths outside the observation region |
| [`Chiral/Families.lean`](../Chiral/Families.lean) | 72 | Uniformly translated flux charges for all twelve local couplings |
| [`Chiral/FamilyColumn.lean`](../Chiral/FamilyColumn.lean) | 76 | Column bound on the total undetected space without a sector or volume factor |
| [`Chiral/FamilyLimits.lean`](../Chiral/FamilyLimits.lean) | 76 | Moving anisotropy and the order of the two limits |
| [`Chiral/FarCompare.lean`](../Chiral/FarCompare.lean) | 58 | The local cost of severing the remote star |
| [`Chiral/FarDrift.lean`](../Chiral/FarDrift.lean) | 88 | Polynomial drift for a change in three distant bonds |
| [`Chiral/FarEnds.lean`](../Chiral/FarEnds.lean) | 101 | The remote spin test for filtered endpoint pairs |
| [`Chiral/FarProduct.lean`](../Chiral/FarProduct.lean) | 115 | Products admitting a commuting approximation with sixth order accuracy |
| [`Chiral/FarStar.lean`](../Chiral/FarStar.lean) | 54 | A commuting approximation to the full six-term star |
| [`Chiral/Fejer.lean`](../Chiral/Fejer.lean) | 136 | Dyadic polynomials for the hard edge of a positive contraction |
| [`Chiral/Fermi.lean`](../Chiral/Fermi.lean) | 82 | Clustering from a Gaussian frequency selector without a principal value |
| [`Chiral/FermiRate.lean`](../Chiral/FermiRate.lean) | 70 | Selecting the time width and the upper spectral cutoff at a given distance |
| [`Chiral/FermiSpin.lean`](../Chiral/FermiSpin.lean) | 70 | Volume-free commutators and two-point bounds at fixed distance |
| [`Chiral/Fibres.lean`](../Chiral/Fibres.lean) | 85 | Direct sums of two-by-two fibres in sublattice order |
| [`Chiral/FieldBand.lean`](../Chiral/FieldBand.lean) | 75 | Exponential splitting and local estimates for the full physical spin model |
| [`Chiral/FieldChern.lean`](../Chiral/FieldChern.lean) | 77 | An unconditional bulk index for the microscopic spin model including cancellations |
| [`Chiral/FieldGap.lean`](../Chiral/FieldGap.lean) | 87 | Uniform slow-profile lower bound and relative error in the original energy units |
| [`Chiral/FieldMirror.lean`](../Chiral/FieldMirror.lean) | 65 | Reflection of one field component by transposition of the full spin matrix |
| [`Chiral/FieldNorm.lean`](../Chiral/FieldNorm.lean) | 84 | Extensive bounds for the two- and three-field matrices |
| [`Chiral/FieldPatch.lean`](../Chiral/FieldPatch.lean) | 145 | The physical cubic coefficient in arbitrary exchange units |
| [`Chiral/FieldRamp.lean`](../Chiral/FieldRamp.lean) | 95 | The microscopic polynomial path in the original physical units |
| [`Chiral/FieldScale.lean`](../Chiral/FieldScale.lean) | 92 | A single small-coupling threshold for all slow drives and the sign of the mass |
| [`Chiral/FieldTheorem.lean`](../Chiral/FieldTheorem.lean) | 88 | The weak-field theorem including the common periodic state and all even moments |
| [`Chiral/FieldTransport.lean`](../Chiral/FieldTransport.lean) | 97 | Continuous quasi-local spectral transport for the simultaneous physical perturbation |
| [`Chiral/FieldWick.lean`](../Chiral/FieldWick.lean) | 61 | All transported finite string words have a common quasi-free bulk limit |
| [`Chiral/FilterCompare.lean`](../Chiral/FilterCompare.lean) | 72 | Uniform perturbation estimates for the two microscopic filters |
| [`Chiral/FilterDrift.lean`](../Chiral/FilterDrift.lean) | 76 | Comparing the two real-time evolutions through a single commutator |
| [`Chiral/FilterEstimate.lean`](../Chiral/FilterEstimate.lean) | 86 | Polynomial transfer from local dynamics to the two filters |
| [`Chiral/FilterProfile.lean`](../Chiral/FilterProfile.lean) | 100 | Arbitrary-order localization of both exact energy filters |
| [`Chiral/FinalBill.lean`](../Chiral/FinalBill.lean) | 86 | Relative and absolute errors at the terminal scale |
| [`Chiral/FinalClear.lean`](../Chiral/FinalClear.lean) | 79 | Reference level spacing, width and local control on all sufficiently large even tori |
| [`Chiral/FinalPlan.lean`](../Chiral/FinalPlan.lean) | 93 | Length and propagation estimates at fixed mass during the final interpolation |
| [`Chiral/FinalSize.lean`](../Chiral/FinalSize.lean) | 76 | A volume-dependent mesh tolerance for a volume-independent relative bound |
| [`Chiral/FineStep.lean`](../Chiral/FineStep.lean) | 74 | Mesh size for one exact filtered step of a finite system |
| [`Chiral/FineTransport.lean`](../Chiral/FineTransport.lean) | 60 | Simultaneous transport of the band and comparison of the Hamiltonian |
| [`Chiral/FiniteGrad.lean`](../Chiral/FiniteGrad.lean) | 121 | Graded differences and their contraction along one-particle vectors |
| [`Chiral/FirstThree.lean`](../Chiral/FirstThree.lean) | 100 | Operator norm control on the first three rows of a spectral multiplier |
| [`Chiral/FixedDelta.lean`](../Chiral/FixedDelta.lean) | 57 | Exact local strength of a kinetic change |
| [`Chiral/FixedSlice.lean`](../Chiral/FixedSlice.lean) | 82 | Exact Wick formula in a massive slice at any center |
| [`Chiral/FlatColumns.lean`](../Chiral/FlatColumns.lean) | 67 | Reduction of an arbitrary clean-window column to one fixed flat sector |
| [`Chiral/FlatError.lean`](../Chiral/FlatError.lean) | 90 | Keeping only the inverse-length error after projection to zero flux |
| [`Chiral/FlatSector.lean`](../Chiral/FlatSector.lean) | 88 | Every nonzero flat sector meets the dimer code |
| [`Chiral/FlatTest.lean`](../Chiral/FlatTest.lean) | 93 | Passing inverse-length errors through the clipped soft-mode test |
| [`Chiral/Flatten.lean`](../Chiral/Flatten.lean) | 172 | The energy lower bound and spectral flattening of a Majorana matrix |
| [`Chiral/FlipBlock.lean`](../Chiral/FlipBlock.lean) | 78 | Converting odd and even columns to two even columns |
| [`Chiral/FlowEnvelope.lean`](../Chiral/FlowEnvelope.lean) | 105 | Transport of the full weighted norm at bounded speed |
| [`Chiral/FluxCost.lean`](../Chiral/FluxCost.lean) | 848 | Cost of a negative plaquette |
| [`Chiral/FluxDensity.lean`](../Chiral/FluxDensity.lean) | 97 | A uniform quadratic flux-density estimate for all states in the first three levels |
| [`Chiral/FluxGap.lean`](../Chiral/FluxGap.lean) | 134 | An explicit size-independent cost per negative face on the original even torus |
| [`Chiral/FluxPenalty.lean`](../Chiral/FluxPenalty.lean) | 102 | A flux penalty uniform through zero chirality |
| [`Chiral/Follows.lean`](../Chiral/Follows.lean) | 66 | One continuous quasi-local unitary for the full low-band path |
| [`Chiral/FormControl.lean`](../Chiral/FormControl.lean) | 70 | Form estimates modulo arbitrary common energy shifts |
| [`Chiral/FormLevels.lean`](../Chiral/FormLevels.lean) | 70 | Stability of the third-to-fourth gap from the accumulated form bound |
| [`Chiral/Fourier.lean`](../Chiral/Fourier.lean) | 150 | Fourier diagonalization of the square of the full chiral generator |
| [`Chiral/FourierTrunc.lean`](../Chiral/FourierTrunc.lean) | 78 | Integration of the low-time Taylor polynomial of a general Schwartz profile |
| [`Chiral/FourthEdge.lean`](../Chiral/FourthEdge.lean) | 66 | The upper accumulation point of the microscopic fourth gap |
| [`Chiral/FourthPlane.lean`](../Chiral/FourthPlane.lean) | 63 | Transferring the upper fourth gap to the self-adjoint generator |
| [`Chiral/FourthRange.lean`](../Chiral/FourthRange.lean) | 89 | Volume-uniform local order of the exact spin conjugation through its remainder |
| [`Chiral/FourthReadings.lean`](../Chiral/FourthReadings.lean) | 70 | Cofinal physical spin states attaining the upper gap |
| [`Chiral/FourthWork.lean`](../Chiral/FourthWork.lean) | 68 | The plane variance inequality with the limsup of actual finite gaps |
| [`Chiral/Fractional.lean`](../Chiral/Fractional.lean) | 106 | Endpoint error of a fractional binomial sum from its differential equation |
| [`Chiral/FrozenFilter.lean`](../Chiral/FrozenFilter.lean) | 67 | Volume-independent error constants for the frozen filters |
| [`Chiral/FrozenFlat.lean`](../Chiral/FrozenFlat.lean) | 56 | Slowly varying second and third order terms on the full zero-flux subspace |
| [`Chiral/FrozenSeed.lean`](../Chiral/FrozenSeed.lean) | 99 | Freezing the slow weights on a fixed ball, with error scaled by the torus length |
| [`Chiral/FullDrive.lean`](../Chiral/FullDrive.lean) | 80 | Uniform gap for every slow drive under explicit size inequalities on the couplings |
| [`Chiral/FullFrequency.lean`](../Chiral/FullFrequency.lean) | 133 | Full-frequency comparison, including zero vertical modes |
| [`Chiral/GapEstimate.lean`](../Chiral/GapEstimate.lean) | 101 | Sharp resolvent estimates across the excitation gap |
| [`Chiral/GapInverse.lean`](../Chiral/GapInverse.lean) | 47 | A bounded inverse with explicit norm control |
| [`Chiral/GapLimit.lean`](../Chiral/GapLimit.lean) | 87 | Thermodynamic limit of the explicitly chiral spin gap and its leading term |
| [`Chiral/GapOverlap.lean`](../Chiral/GapOverlap.lean) | 85 | Band projection variation from the off-diagonal residual |
| [`Chiral/GapRange.lean`](../Chiral/GapRange.lean) | 86 | Invertibility of the shifted generator below the excitation threshold |
| [`Chiral/GapRay.lean`](../Chiral/GapRay.lean) | 75 | Energy denominators from the fourth level up |
| [`Chiral/GapUpper.lean`](../Chiral/GapUpper.lean) | 113 | Two-sided spin gap with a quantitative finite-grid error |
| [`Chiral/Gate.lean`](../Chiral/Gate.lean) | 71 | One local unitary gate with a second-order discretization cost |
| [`Chiral/GateLocal.lean`](../Chiral/GateLocal.lean) | 102 | Changing the unperturbed filter costs a cubic local error and zero flux compression |
| [`Chiral/Gauge.lean`](../Chiral/Gauge.lean) | 140 | Sitewise estimates for twisted and untwisted periodic link fields |
| [`Chiral/GaugeChange.lean`](../Chiral/GaugeChange.lean) | 91 | The spin rotation and the compensating one-particle gauge |
| [`Chiral/Generator.lean`](../Chiral/Generator.lean) | 152 | One-particle operator as a polynomial of edge involutions |
| [`Chiral/Geometric.lean`](../Chiral/Geometric.lean) | 103 | A positive trigonometric polynomial localizing a shifted grid |
| [`Chiral/GradFlow.lean`](../Chiral/GradFlow.lean) | 90 | Exact intertwining of graded differences under a partial exchange |
| [`Chiral/Grade.lean`](../Chiral/Grade.lean) | 97 | Flux grading of the two and three insertions |
| [`Chiral/Gram.lean`](../Chiral/Gram.lean) | 81 | Real Gram inequalities in arbitrary mixed spin states |
| [`Chiral/GramBound.lean`](../Chiral/GramBound.lean) | 79 | Gram bounds for trial columns without a finite-section assumption |
| [`Chiral/GraphAdjoint.lean`](../Chiral/GraphAdjoint.lean) | 82 | Self-adjointness from a dense core of analytic vectors |
| [`Chiral/GraphCore.lean`](../Chiral/GraphCore.lean) | 72 | Closed graphs of densely defined symmetric relations |
| [`Chiral/GraphShift.lean`](../Chiral/GraphShift.lean) | 74 | The imaginary shifts have closed range |
| [`Chiral/Green.lean`](../Chiral/Green.lean) | 78 | The periodic two-sublattice Green function as a discrete Fourier multiplier |
| [`Chiral/GreenEntry.lean`](../Chiral/GreenEntry.lean) | 72 | The 2 by 2 Green matrix at a genuine bond of the torus |
| [`Chiral/Grid.lean`](../Chiral/Grid.lean) | 104 | Finite Fourier grid and exact norm identity for a shifted geometric sum |
| [`Chiral/GridBound.lean`](../Chiral/GridBound.lean) | 117 | Approximating the continuous dispersion on a general twisted grid |
| [`Chiral/Growth.lean`](../Chiral/Growth.lean) | 110 | Determinant growth controlled by a single positive majorant |
| [`Chiral/GrowthOrder.lean`](../Chiral/GrowthOrder.lean) | 94 | Bookkeeping for powers of a common large integer |
| [`Chiral/GrowthRate.lean`](../Chiral/GrowthRate.lean) | 67 | Summable growth bounds for the number of Taylor steps and the lattice area |
| [`Chiral/HaarTest.lean`](../Chiral/HaarTest.lean) | 80 | Uniqueness from integration against all string modes |
| [`Chiral/HalfBound.lean`](../Chiral/HalfBound.lean) | 72 | Downward recurrence for odd moments at finite volume |
| [`Chiral/HalfCut.lean`](../Chiral/HalfCut.lean) | 113 | A half-height cut and a dimension-free estimate on discarded columns |
| [`Chiral/HalfError.lean`](../Chiral/HalfError.lean) | 87 | A uniform bound at the two Dirac points and away from them |
| [`Chiral/HalfSeed.lean`](../Chiral/HalfSeed.lean) | 93 | Two high moments from a single binomial sum and two walk accumulators |
| [`Chiral/HalfStep.lean`](../Chiral/HalfStep.lean) | 76 | A finite-grid recurrence with an explicit algebraic remainder |
| [`Chiral/HardColumn.lean`](../Chiral/HardColumn.lean) | 58 | A physical spin column below the gap after exact vacuum exchange |
| [`Chiral/HardFixed.lean`](../Chiral/HardFixed.lean) | 68 | The exact two-vacuum identity for the hard exchange |
| [`Chiral/HardVacuum.lean`](../Chiral/HardVacuum.lean) | 69 | The localized hard generator kills two high-mode vacua up to the column defect |
| [`Chiral/HermFilter.lean`](../Chiral/HermFilter.lean) | 71 | Hermiticity of each ordered polarization |
| [`Chiral/HighRows.lean`](../Chiral/HighRows.lean) | 71 | Clifford vacuum equations on a central ball for the high-frequency cutoff |
| [`Chiral/Holonomy.lean`](../Chiral/Holonomy.lean) | 178 | Holonomies and a globally twisted grid for every flat sign field |
| [`Chiral/Identification.lean`](../Chiral/Identification.lean) | 119 | Reading the microscopic coefficient from the fourth spin level |
| [`Chiral/Indist.lean`](../Chiral/Indist.lean) | 69 | Exponential splitting from local indistinguishability of the three-state band |
| [`Chiral/InitPlan.lean`](../Chiral/InitPlan.lean) | 94 | Propagation from the solvable spin model to the first cutoff |
| [`Chiral/InitialPrices.lean`](../Chiral/InitialPrices.lean) | 70 | Energy, locality and form costs for explicit shell parameters |
| [`Chiral/InitialRadius.lean`](../Chiral/InitialRadius.lean) | 61 | Simultaneous choice of lengths and frequencies using one large integer |
| [`Chiral/InitialSetup.lean`](../Chiral/InitialSetup.lean) | 57 | A single lower bound on the integer N works for all thresholds between N to the negative K and one |
| [`Chiral/InnerSoft.lean`](../Chiral/InnerSoft.lean) | 83 | Contractive local generators for both parts of the frequency partition |
| [`Chiral/Integration.lean`](../Chiral/Integration.lean) | 101 | Integration by parts in a pure Clifford vacuum |
| [`Chiral/InvBlock.lean`](../Chiral/InvBlock.lean) | 62 | Schur block inverse and its four entries needed by the rank-two formula |
| [`Chiral/IsolateSeed.lean`](../Chiral/IsolateSeed.lean) | 105 | Exact eight-cell-radius restriction of the compressed filters |
| [`Chiral/Isotropic.lean`](../Chiral/Isotropic.lean) | 109 | Exact isotropic minimum at the two Dirac nodes |
| [`Chiral/IsotropicResponse.lean`](../Chiral/IsotropicResponse.lean) | 60 | Explicit bounds in microscopic energy units near the isotropic point |
| [`Chiral/JetForm.lean`](../Chiral/JetForm.lean) | 127 | Nodal sums in an arbitrary oriented plane frame |
| [`Chiral/JetResponse.lean`](../Chiral/JetResponse.lean) | 86 | Exact identification of plane sums and the nodal tests of the gap iteration |
| [`Chiral/JetRules.lean`](../Chiral/JetRules.lean) | 78 | Repeated commutators of finite sums, scalar multiples and products with constants of motion |
| [`Chiral/JetStep.lean`](../Chiral/JetStep.lean) | 75 | Decay of the change on adding a single layer of sites |
| [`Chiral/JetSymmetry.lean`](../Chiral/JetSymmetry.lean) | 94 | Antisymmetry and imaginary character of the physical double derivative |
| [`Chiral/JetTail.lean`](../Chiral/JetTail.lean) | 99 | A summable uniform tail for nodal responses of rapidly localized operators |
| [`Chiral/Joins.lean`](../Chiral/Joins.lean) | 75 | Composing local unitary comparisons along a Lipschitz path |
| [`Chiral/JointBlock.lean`](../Chiral/JointBlock.lean) | 76 | The full joint eigenspace in a fixed gauge sector |
| [`Chiral/LastGap.lean`](../Chiral/LastGap.lean) | 70 | Complete the residual interpolation without a perturbed gap hypothesis |
| [`Chiral/LastSegment.lean`](../Chiral/LastSegment.lean) | 94 | Closing one increment of the final interpolation |
| [`Chiral/LayerMatch.lean`](../Chiral/LayerMatch.lean) | 69 | The filtered counterterm at one centre |
| [`Chiral/Layers.lean`](../Chiral/Layers.lean) | 109 | Finite range layers of a spin interaction |
| [`Chiral/LegAction.lean`](../Chiral/LegAction.lean) | 75 | Commutators of the spectator-dressed spin operators with the kinetic energy |
| [`Chiral/LegFourier.lean`](../Chiral/LegFourier.lean) | 100 | The centered Fourier transform of a spin leg at a general bond |
| [`Chiral/LegInverse.lean`](../Chiral/LegInverse.lean) | 93 | Endpoint reconstruction with explicit operator-norm control at missing frequencies |
| [`Chiral/Legs.lean`](../Chiral/Legs.lean) | 151 | Clifford legs from a tree of Pauli paths |
| [`Chiral/LeibnizDomain.lean`](../Chiral/LeibnizDomain.lean) | 52 | The generator implements spin commutators throughout its domain |
| [`Chiral/Length.lean`](../Chiral/Length.lean) | 66 | Localized summands at a variable radius and an arbitrary order |
| [`Chiral/LiftRadius.lean`](../Chiral/LiftRadius.lean) | 77 | Choosing a single ball for an arbitrary localized summand |
| [`Chiral/LightCone.lean`](../Chiral/LightCone.lean) | 89 | Lieb–Robinson bounds on periodic tori at arbitrary scale |
| [`Chiral/LightWindow.lean`](../Chiral/LightWindow.lean) | 77 | Control of the lost norm inside a time window |
| [`Chiral/LimitsTest.lean`](../Chiral/LimitsTest.lean) | 77 | Reduction of a common plane limit to comparisons at two arbitrary volumes |
| [`Chiral/LinkBand.lean`](../Chiral/LinkBand.lean) | 104 | Compactness converts transported projections with small errors to exact intertwiners |
| [`Chiral/Live.lean`](../Chiral/Live.lean) | 82 | Uniqueness of an active spin sector with prescribed boundary signs |
| [`Chiral/LocalBand.lean`](../Chiral/LocalBand.lean) | 95 | Exponential local indistinguishability in the explicit chiral spin band |
| [`Chiral/LocalDrift.lean`](../Chiral/LocalDrift.lean) | 74 | Localizing the continuation generator for one finite-range spin term |
| [`Chiral/LocalEnergy.lean`](../Chiral/LocalEnergy.lean) | 70 | Energy above the lowest state and the error due to the band width |
| [`Chiral/LocalGauge.lean`](../Chiral/LocalGauge.lean) | 78 | Agreement with a flat hopping matrix on the cleared region |
| [`Chiral/LocalImage.lean`](../Chiral/LocalImage.lean) | 63 | A uniform quasi-local approximation at every center and every fixed moment |
| [`Chiral/LocalNumber.lean`](../Chiral/LocalNumber.lean) | 95 | Local occupation of high modes, including in sectors with a singular hopping matrix |
| [`Chiral/LocalPoincare.lean`](../Chiral/LocalPoincare.lean) | 72 | A uniform Poincaré estimate for local spin excitations with vanishing size error |
| [`Chiral/LocalSeed.lean`](../Chiral/LocalSeed.lean) | 132 | The four types of insertions with the actual varying cell weights |
| [`Chiral/LocalStream.lean`](../Chiral/LocalStream.lean) | 83 | One common cofinal choice for all bounded local spin observations |
| [`Chiral/LocalSum.lean`](../Chiral/LocalSum.lean) | 110 | Local compression on the sum of the three spin vacua |
| [`Chiral/LocalTail.lean`](../Chiral/LocalTail.lean) | 77 | Duhamel remainders at a prescribed large length |
| [`Chiral/LocalVectors.lean`](../Chiral/LocalVectors.lean) | 91 | Local test vectors modulo eventual spin identities |
| [`Chiral/LogWitness.lean`](../Chiral/LogWitness.lean) | 89 | Integrating the rational witness analytically, including zero-frequency atoms |
| [`Chiral/LongLift.lean`](../Chiral/LongLift.lean) | 65 | Removing a short part and putting the tail back exactly |
| [`Chiral/LossScale.lean`](../Chiral/LossScale.lean) | 65 | Retaining the exterior of a truncated interaction |
| [`Chiral/LowDivision.lean`](../Chiral/LowDivision.lean) | 82 | Spectral division of an operator annihilating all states below a specified threshold |
| [`Chiral/LowGate.lean`](../Chiral/LowGate.lean) | 94 | The massive channel annihilates an entire low energy window |
| [`Chiral/LowRelative.lean`](../Chiral/LowRelative.lean) | 48 | Relative stability for arbitrary spin terms killing the low-energy space |
| [`Chiral/LowRows.lean`](../Chiral/LowRows.lean) | 81 | The positive-frequency rows kill every low energy column |
| [`Chiral/LowSector.lean`](../Chiral/LowSector.lean) | 74 | Simultaneous stationarity over the entire closed low energy interval |
| [`Chiral/MainStatement.lean`](../Chiral/MainStatement.lean) | 740 | Theorem I for the spin-1/2 honeycomb model |
| [`Chiral/Marked.lean`](../Chiral/Marked.lean) | 90 | Control of the exceptional columns separately from the two nodal directions |
| [`Chiral/MaskCapture.lean`](../Chiral/MaskCapture.lean) | 82 | Uniform high-frequency capture after a physical change of sector |
| [`Chiral/MaskCostPlane.lean`](../Chiral/MaskCostPlane.lean) | 68 | Nuclear and nodal decompositions for the spin rotation on a ball |
| [`Chiral/MaskSupport.lean`](../Chiral/MaskSupport.lean) | 82 | Frequency support and contraction of the real part of the partial exchange |
| [`Chiral/MaskTail.lean`](../Chiral/MaskTail.lean) | 72 | Operator-norm decay of the cutoff uniformly in all flux backgrounds |
| [`Chiral/Mass.lean`](../Chiral/Mass.lean) | 113 | Uniform bulk gap and the cubic error of the reference mass |
| [`Chiral/MassMotion.lean`](../Chiral/MassMotion.lean) | 116 | A fixed open patch with strictly positive microscopic mass coefficient |
| [`Chiral/MassPower.lean`](../Chiral/MassPower.lean) | 73 | Converting the cancellation inequality into a uniform fourth-order budget |
| [`Chiral/MatchFacts.lean`](../Chiral/MatchFacts.lean) | 73 | Composition and scalar control for low-energy matches |
| [`Chiral/MatrixRoot.lean`](../Chiral/MatrixRoot.lean) | 104 | Local functional calculus by matching matrix powers |
| [`Chiral/MeanTail.lean`](../Chiral/MeanTail.lean) | 90 | Using reference indistinguishability for dressed observables with a polynomial tail |
| [`Chiral/MeasuredDrift.lean`](../Chiral/MeasuredDrift.lean) | 91 | Duhamel estimates under arbitrary bounded linear observations |
| [`Chiral/MeasuredFamily.lean`](../Chiral/MeasuredFamily.lean) | 76 | Fourth-gap asymptotics for exchange and field families |
| [`Chiral/Meeting.lean`](../Chiral/Meeting.lean) | 108 | Interaction commutators lose two spatial moments in two dimensions |
| [`Chiral/MeshProjection.lean`](../Chiral/MeshProjection.lean) | 100 | A fixed ordered product approximates the exact band projector |
| [`Chiral/MeshRead.lean`](../Chiral/MeshRead.lean) | 68 | Local measurements made with approximate band transport |
| [`Chiral/MetricAction.lean`](../Chiral/MetricAction.lean) | 93 | Control of the true spin kinetic energy on the reflected columns |
| [`Chiral/MetricColumns.lean`](../Chiral/MetricColumns.lean) | 88 | Auxiliary columns used in the positive Gram metric |
| [`Chiral/MetricCompare.lean`](../Chiral/MetricCompare.lean) | 79 | Transport of the reflected kinetic form without a volume-dependent norm |
| [`Chiral/MetricEntries.lean`](../Chiral/MetricEntries.lean) | 76 | Exact inequalities for the vacuum entry, overlap and quadratic form |
| [`Chiral/MetricInteger.lean`](../Chiral/MetricInteger.lean) | 87 | Reading the integer energy and Gram forms |
| [`Chiral/MetricTrial.lean`](../Chiral/MetricTrial.lean) | 100 | Three physical Gram bounds and the trial vacuum component |
| [`Chiral/Microscopic.lean`](../Chiral/Microscopic.lean) | 214 | Microscopic chiral Hamiltonian and the four face color classes |
| [`Chiral/MirrorPair.lean`](../Chiral/MirrorPair.lean) | 62 | Identical full spectra with opposite Chern numbers |
| [`Chiral/MirrorSign.lean`](../Chiral/MirrorSign.lean) | 63 | Orientation at fixed positive three-spin bias |
| [`Chiral/MirrorSignal.lean`](../Chiral/MirrorSignal.lean) | 66 | An isospectral partner and a single bias of fixed sign |
| [`Chiral/MirrorTwins.lean`](../Chiral/MirrorTwins.lean) | 56 | The unbiased spectrum cannot determine the orientation |
| [`Chiral/Mix.lean`](../Chiral/Mix.lean) | 92 | Clifford mixing with a real one-particle matrix |
| [`Chiral/MixCompare.lean`](../Chiral/MixCompare.lean) | 112 | From a single compressed one-particle propagator estimate to the physical rotation |
| [`Chiral/MixFlow.lean`](../Chiral/MixFlow.lean) | 89 | Evolution of paired Majoranas through a single complex one-particle exponential |
| [`Chiral/MixJets.lean`](../Chiral/MixJets.lean) | 65 | The cost of rotating the low frequencies in one spatial window |
| [`Chiral/MixRows.lean`](../Chiral/MixRows.lean) | 66 | Localized generators as sums of row products in the doubled representation |
| [`Chiral/MixWindow.lean`](../Chiral/MixWindow.lean) | 70 | A local two-rotation replacement for the exact exchange of the copies |
| [`Chiral/MixedFamily.lean`](../Chiral/MixedFamily.lean) | 72 | Fourth-gap asymptotics for families with an explicit three-spin term |
| [`Chiral/Mode.lean`](../Chiral/Mode.lean) | 135 | The real rank-one orbital and the periodic sign reversal |
| [`Chiral/ModeMask.lean`](../Chiral/ModeMask.lean) | 112 | Positive-frequency masks at an arbitrary threshold |
| [`Chiral/ModeTriple.lean`](../Chiral/ModeTriple.lean) | 73 | Explicit integer-valued coordinates on all three arms of every star |
| [`Chiral/Model.lean`](../Chiral/Model.lean) | 44 | Flux observables and auxiliary twist energies |
| [`Chiral/Modulate.lean`](../Chiral/Modulate.lean) | 79 | A small modulation preserves finite nuclear cost |
| [`Chiral/Moment.lean`](../Chiral/Moment.lean) | 162 | Comparison of square-root expectations by matching finitely many moments |
| [`Chiral/MomentFlow.lean`](../Chiral/MomentFlow.lean) | 79 | Controlling the full unitary evolution by repeated commutators on a vacuum |
| [`Chiral/MomentProduct.lean`](../Chiral/MomentProduct.lean) | 84 | Energy moments of operators with bounded repeated commutators |
| [`Chiral/Momentum.lean`](../Chiral/Momentum.lean) | 72 | Normalized Haar measure and arbitrary translates of the momentum grid |
| [`Chiral/MomentumBound.lean`](../Chiral/MomentumBound.lean) | 43 | Observable spin intensities for the full microscopic phase |
| [`Chiral/MomentumEntry.lean`](../Chiral/MomentumEntry.lean) | 57 | From the exact vacuum bundle to the discrete Fourier coefficient |
| [`Chiral/MomentumLimit.lean`](../Chiral/MomentumLimit.lean) | 81 | Uniform convergence of shifted grid averages to normalized Haar integrals |
| [`Chiral/MotionForm.lean`](../Chiral/MotionForm.lean) | 91 | Two simultaneous samples in a common flux sector |
| [`Chiral/MotionSum.lean`](../Chiral/MotionSum.lean) | 86 | Uniform change of vacuum and both external waves |
| [`Chiral/MoveChannel.lean`](../Chiral/MoveChannel.lean) | 65 | Transferring a filter between the two Hamiltonians on all low columns |
| [`Chiral/MovedFilter.lean`](../Chiral/MovedFilter.lean) | 61 | Applying the low-energy estimate to the filtered derivative in the moving frame |
| [`Chiral/MovingFrame.lean`](../Chiral/MovingFrame.lean) | 72 | The right generator in the interaction picture |
| [`Chiral/Multiplier.lean`](../Chiral/Multiplier.lean) | 82 | Spectral multipliers on energy differences, also at degeneracies |
| [`Chiral/NarrowControl.lean`](../Chiral/NarrowControl.lean) | 60 | Closure of the soft-column comparison, including the odd parity and the empty-disk cases |
| [`Chiral/NarrowEnergy.lean`](../Chiral/NarrowEnergy.lean) | 52 | Volume-independent excitation energy moments for the transferred spin column |
| [`Chiral/NearRoot.lean`](../Chiral/NearRoot.lean) | 71 | Uniform approximation from local powers, without a density bound |
| [`Chiral/Nest.lean`](../Chiral/Nest.lean) | 79 | Growing windows and their summed one-particle cost |
| [`Chiral/NoSoft.lean`](../Chiral/NoSoft.lean) | 58 | Exact disappearance of the low part at a threshold below the one-particle gap |
| [`Chiral/NodeAverage.lean`](../Chiral/NodeAverage.lean) | 72 | A real three-cell average removes equal-cone waves |
| [`Chiral/NodeBonds.lean`](../Chiral/NodeBonds.lean) | 90 | Two endpoints give an exact determinant of the external waves |
| [`Chiral/NodeCAR.lean`](../Chiral/NodeCAR.lean) | 71 | Clifford relations without any alias in the nodal box |
| [`Chiral/NodeCancel.lean`](../Chiral/NodeCancel.lean) | 81 | Transfer of a vanishing plane response to a finite-volume anchor |
| [`Chiral/NodeChange.lean`](../Chiral/NodeChange.lean) | 84 | Changing vacua in a finite nodal sum |
| [`Chiral/NodeConv.lean`](../Chiral/NodeConv.lean) | 85 | A convergent finite nodal test for every family seen by plane probes |
| [`Chiral/NodeCover.lean`](../Chiral/NodeCover.lean) | 79 | Locating both coordinates in the same cone even with shifted exchanges |
| [`Chiral/NodeDual.lean`](../Chiral/NodeDual.lean) | 83 | The two opposite-cone entries of a Hermitian response |
| [`Chiral/NodeEven.lean`](../Chiral/NodeEven.lean) | 72 | The real exchange counterterms eliminate all opposite-cone responses even in the field |
| [`Chiral/NodeFlip.lean`](../Chiral/NodeFlip.lean) | 94 | Inversion exchanges sublattices with the oriented Majorana sign |
| [`Chiral/NodeLimit.lean`](../Chiral/NodeLimit.lean) | 115 | Plane response at all four nodal waves and its uniform volume control |
| [`Chiral/NodeMotion.lean`](../Chiral/NodeMotion.lean) | 87 | Plane response under translation |
| [`Chiral/NodeOdd.lean`](../Chiral/NodeOdd.lean) | 80 | Normalization of the chiral correction from a star and its inversion |
| [`Chiral/NodePair.lean`](../Chiral/NodePair.lean) | 72 | Nodal test on an oriented quadratic Majorana term |
| [`Chiral/NodeRelocate.lean`](../Chiral/NodeRelocate.lean) | 92 | Translation of a compactly supported nodal response in an arbitrary flat sector |
| [`Chiral/NodeSelection.lean`](../Chiral/NodeSelection.lean) | 76 | Even and odd field selection in the full plane response |
| [`Chiral/NodeShift.lean`](../Chiral/NodeShift.lean) | 117 | Change of marked cell and the corresponding Clifford frame |
| [`Chiral/NodeSolve.lean`](../Chiral/NodeSolve.lean) | 75 | Resolving a complex opposite-cone entry into two real exchanges |
| [`Chiral/NodeTest.lean`](../Chiral/NodeTest.lean) | 78 | The finite nodal test after simultaneous changes of the couplings and mass |
| [`Chiral/NodeValues.lean`](../Chiral/NodeValues.lean) | 92 | Signs and normalizations of the two microscopic counterterms |
| [`Chiral/Nodes.lean`](../Chiral/Nodes.lean) | 131 | Exact node pair, oriented mass and a uniform off-shell bound |
| [`Chiral/Nodes14.lean`](../Chiral/Nodes14.lean) | 124 | Exact integer witness for a reversed-edge vacuum cost |
| [`Chiral/Nuclear.lean`](../Chiral/Nuclear.lean) | 88 | Finite rank decompositions and Clifford contraction without an ambient dimension loss |
| [`Chiral/NuclearLeft.lean`](../Chiral/NuclearLeft.lean) | 76 | Finite nuclear decompositions under contractions of the output |
| [`Chiral/NumberTest.lean`](../Chiral/NumberTest.lean) | 79 | Exact detection of nonempty high-mode sectors |
| [`Chiral/ObservedLocal.lean`](../Chiral/ObservedLocal.lean) | 76 | Lipschitz estimates including every spatial moment of the filter |
| [`Chiral/Occupied.lean`](../Chiral/Occupied.lean) | 85 | Hermitian rank-one negative spectral line on the oriented torus |
| [`Chiral/OddBoxes.lean`](../Chiral/OddBoxes.lean) | 93 | Propagation of the full rounding and finite-size errors to the first odd moment |
| [`Chiral/OffDiag.lean`](../Chiral/OffDiag.lean) | 122 | Boundary measurements outside a ball and exact off-diagonal cancellation |
| [`Chiral/OneEdge.lean`](../Chiral/OneEdge.lean) | 81 | Averaged one-direction bounds and a rotation-independent energy estimate |
| [`Chiral/OneFlip.lean`](../Chiral/OneFlip.lean) | 38 | A uniform cost for reversing one edge of the periodic isotropic lattice |
| [`Chiral/OneSide.lean`](../Chiral/OneSide.lean) | 73 | Replacing a compressed representative at a smaller filter scale |
| [`Chiral/Orbit.lean`](../Chiral/Orbit.lean) | 111 | Exterior spin orbits and the well-defined image of a stabilized corner |
| [`Chiral/OrbitAccuracy.lean`](../Chiral/OrbitAccuracy.lean) | 66 | Arbitrary inverse powers at a fixed polynomial energy scale |
| [`Chiral/OrbitBudget.lean`](../Chiral/OrbitBudget.lean) | 102 | Paying for all spatial shells with one power of the initial mask error |
| [`Chiral/OrbitNorm.lean`](../Chiral/OrbitNorm.lean) | 114 | A contractive local lift by the exterior Pauli orbit |
| [`Chiral/OrbitRadius.lean`](../Chiral/OrbitRadius.lean) | 64 | Radius of the spin lift at prescribed accuracy |
| [`Chiral/OrbitSizes.lean`](../Chiral/OrbitSizes.lean) | 63 | Simultaneous choice of spatial and spectral truncations |
| [`Chiral/OrbitStep.lean`](../Chiral/OrbitStep.lean) | 58 | Correcting a local representative by the norm of its missing corner |
| [`Chiral/OrbitWave.lean`](../Chiral/OrbitWave.lean) | 92 | Plane waves on an unwrapped square in any flat gauge |
| [`Chiral/Ordered.lean`](../Chiral/Ordered.lean) | 67 | Time ordered products for growing numbers of small uniform increments |
| [`Chiral/OrderedCut.lean`](../Chiral/OrderedCut.lean) | 89 | A truncation estimate for arbitrarily long time-ordered products |
| [`Chiral/OrderedLimit.lean`](../Chiral/OrderedLimit.lean) | 87 | Two-volume comparison for global ordered flows with arbitrary mesh sizes |
| [`Chiral/Oscillation.lean`](../Chiral/Oscillation.lean) | 103 | A dimension-independent bound by factored graded differences |
| [`Chiral/OuterCost.lean`](../Chiral/OuterCost.lean) | 91 | A summable commutator bound for remote generator centers |
| [`Chiral/OuterFlow.lean`](../Chiral/OuterFlow.lean) | 79 | Rotation in a truncated spatial region compared to the full evolution |
| [`Chiral/Outside.lean`](../Chiral/Outside.lean) | 168 | Outside a ball every string to the opposite corner acts in the commutant |
| [`Chiral/OutsideAction.lean`](../Chiral/OutsideAction.lean) | 116 | Pauli rotations in the complement of a cell ball |
| [`Chiral/Packed.lean`](../Chiral/Packed.lean) | 76 | Separating finitely many principal waves from a controlled nuclear remainder |
| [`Chiral/Packet.lean`](../Chiral/Packet.lean) | 99 | Wave packets of positive-energy spin modes |
| [`Chiral/PacketEnergy.lean`](../Chiral/PacketEnergy.lean) | 70 | Energy and domain of finite spin wave packets |
| [`Chiral/Pads.lean`](../Chiral/Pads.lean) | 105 | Cell windows for flux checks and one-particle rows |
| [`Chiral/PairedFilter.lean`](../Chiral/PairedFilter.lean) | 72 | Two-coupling estimates for the elementary factors |
| [`Chiral/PairedMesh.lean`](../Chiral/PairedMesh.lean) | 86 | Simultaneous control of the transported reference state on both volumes |
| [`Chiral/Pairing.lean`](../Chiral/Pairing.lean) | 99 | Wick recursion for indexed products in a polarized Clifford representation |
| [`Chiral/PairingWeights.lean`](../Chiral/PairingWeights.lean) | 67 | Multilinearity of Wick contraction with repeated or rephased legs |
| [`Chiral/Parity.lean`](../Chiral/Parity.lean) | 899 | Face relations, parity and the spectral min-max principle |
| [`Chiral/ParityFilter.lean`](../Chiral/ParityFilter.lean) | 105 | Time reversal signs for the multilinear filters |
| [`Chiral/ParityScale.lean`](../Chiral/ParityScale.lean) | 51 | Larger volumes suppress the influence of the auxiliary parity reversal |
| [`Chiral/Patch.lean`](../Chiral/Patch.lean) | 134 | Trivializing a flat U(1) connection on a finite square |
| [`Chiral/Penalty.lean`](../Chiral/Penalty.lean) | 94 | A uniform lower bound per frustrated face at arbitrary exchange ratios |
| [`Chiral/Pencil.lean`](../Chiral/Pencil.lean) | 123 | A sharp circular determinant inequality for a Hermitian matrix and arbitrary unitary twist |
| [`Chiral/PencilRatio.lean`](../Chiral/PencilRatio.lean) | 109 | From the integer witness to the determinant bound at one frequency |
| [`Chiral/PeriodicCoefficient.lean`](../Chiral/PeriodicCoefficient.lean) | 61 | The isotropic physical coefficient as part of the exact transformed Hamiltonian |
| [`Chiral/PeriodicGenerator.lean`](../Chiral/PeriodicGenerator.lean) | 64 | The self-adjoint Hamiltonian on the periodic Hilbert space |
| [`Chiral/PeriodicMode.lean`](../Chiral/PeriodicMode.lean) | 139 | The physical periodic spin spectrum contains the entire one-particle grid |
| [`Chiral/PeriodicOrders.lean`](../Chiral/PeriodicOrders.lean) | 59 | One common periodic physical vacuum block and fourth-order bounds for arbitrary couplings |
| [`Chiral/PeriodicSpace.lean`](../Chiral/PeriodicSpace.lean) | 50 | The periodic spin GNS representation and the isolated vacuum |
| [`Chiral/PhaseAverage.lean`](../Chiral/PhaseAverage.lean) | 1222 | A determinant comparison with a quantitative loss |
| [`Chiral/PhaseLimit.lean`](../Chiral/PhaseLimit.lean) | 103 | Uniform approximation of complex limits with a prescribed conjugation symmetry |
| [`Chiral/PhysicalCompare.lean`](../Chiral/PhysicalCompare.lean) | 146 | Comparison on the physical sector, without expanding a local observable |
| [`Chiral/PhysicalCone.lean`](../Chiral/PhysicalCone.lean) | 67 | Lieb–Robinson estimate for the full spin Hamiltonian |
| [`Chiral/PhysicalCopy.lean`](../Chiral/PhysicalCopy.lean) | 79 | Local embedding and the column estimate in terms of a single soft rotation |
| [`Chiral/PhysicalKet.lean`](../Chiral/PhysicalKet.lean) | 86 | Pulling the trial columns back to the physical sector |
| [`Chiral/PhysicalLimit.lean`](../Chiral/PhysicalLimit.lean) | 76 | Common plane values of every original spin word for the simultaneous perturbation |
| [`Chiral/PhysicalPort.lean`](../Chiral/PhysicalPort.lean) | 84 | Exact endpoint identities and operator-norm errors on a spin edge |
| [`Chiral/PhysicalPrice.lean`](../Chiral/PhysicalPrice.lean) | 71 | Total price error on a normalized trial column |
| [`Chiral/PhysicalSystem.lean`](../Chiral/PhysicalSystem.lean) | 77 | A spin realization of the star with the genuine positive inverse |
| [`Chiral/PhysicalTrial.lean`](../Chiral/PhysicalTrial.lean) | 78 | Certified bounds for both full physical residuals |
| [`Chiral/PinchEven.lean`](../Chiral/PinchEven.lean) | 113 | A commutator bound proportional only to the number of observed Majoranas |
| [`Chiral/PlanBill.lean`](../Chiral/PlanBill.lean) | 52 | Closure of all the scalar conditions for a filtered step |
| [`Chiral/PlanCosts.lean`](../Chiral/PlanCosts.lean) | 81 | A summable relative bound and a quadratic estimate at each step |
| [`Chiral/PlanEstimate.lean`](../Chiral/PlanEstimate.lean) | 80 | Estimate of the many-body gap relative to the bulk mass |
| [`Chiral/PlanInput.lean`](../Chiral/PlanInput.lean) | 76 | The input used at every step and the finite-volume hypotheses on a lift |
| [`Chiral/PlanIteration.lean`](../Chiral/PlanIteration.lean) | 68 | Iterating up to any prescribed last scale with no intermediate gap hypothesis |
| [`Chiral/PlanLift.lean`](../Chiral/PlanLift.lean) | 82 | Margins for convolution, clipping and the two-cone expansion |
| [`Chiral/PlanNodes.lean`](../Chiral/PlanNodes.lean) | 64 | Fitting both spin representatives into their assigned strengths |
| [`Chiral/PlanPowers.lean`](../Chiral/PlanPowers.lean) | 88 | Exponent comparisons for the two sources of the quadratic error |
| [`Chiral/PlanTime.lean`](../Chiral/PlanTime.lean) | 105 | Common time and length inequalities for every transition |
| [`Chiral/PlanWindow.lean`](../Chiral/PlanWindow.lean) | 70 | Ordered limits for matching and for relative bounds |
| [`Chiral/PlaneAngle.lean`](../Chiral/PlaneAngle.lean) | 90 | Joint contraction limits in the four directions of a star |
| [`Chiral/PlaneApprox.lean`](../Chiral/PlaneApprox.lean) | 110 | Uniform approximation of spin columns on sufficiently large tori |
| [`Chiral/PlaneBondList.lean`](../Chiral/PlaneBondList.lean) | 73 | Representatives for the parity span and cancellation of doubled letters |
| [`Chiral/PlaneCAR.lean`](../Chiral/PlaneCAR.lean) | 80 | Canonical anticommutation relations including both missing frequencies |
| [`Chiral/PlaneChain.lean`](../Chiral/PlaneChain.lean) | 86 | Representing planar bond products inside the graded representation |
| [`Chiral/PlaneCharged.lean`](../Chiral/PlaneCharged.lean) | 58 | Detection by a finite-volume product of faces |
| [`Chiral/PlaneCuts.lean`](../Chiral/PlaneCuts.lean) | 62 | The local limit of the contracting coefficients on a smoothed positive-energy band |
| [`Chiral/PlaneDegree.lean`](../Chiral/PlaneDegree.lean) | 72 | Degree-preserving action of the kinetic operator on vacuum words |
| [`Chiral/PlaneDerivation.lean`](../Chiral/PlaneDerivation.lean) | 57 | The local commutator with the infinite microscopic interaction |
| [`Chiral/PlaneDisk.lean`](../Chiral/PlaneDisk.lean) | 74 | Uniformly small local Clifford weight at low energy, including the exact zero modes |
| [`Chiral/PlaneDoubleLimit.lean`](../Chiral/PlaneDoubleLimit.lean) | 73 | Fixed polynomials in the one-particle Hamiltonian at varying mass |
| [`Chiral/PlaneEmbed.lean`](../Chiral/PlaneEmbed.lean) | 72 | Stabilization of every finite patch on large tori |
| [`Chiral/PlaneEnergy.lean`](../Chiral/PlaneEnergy.lean) | 67 | Energy inequality on the full local complex spin algebra |
| [`Chiral/PlaneEntry.lean`](../Chiral/PlaneEntry.lean) | 64 | One-particle hopping in the oriented plane coordinates |
| [`Chiral/PlaneExpand.lean`](../Chiral/PlaneExpand.lean) | 74 | Lifting each local bond to the common even Clifford representation |
| [`Chiral/PlaneFixed.lean`](../Chiral/PlaneFixed.lean) | 98 | A contraction argument for uniformly approximable vacuum columns |
| [`Chiral/PlaneFree.lean`](../Chiral/PlaneFree.lean) | 93 | Neumann approximation at a shift depending only on word degree |
| [`Chiral/PlaneHop.lean`](../Chiral/PlaneHop.lean) | 88 | The one-particle row recursion on signed lattice coordinates |
| [`Chiral/PlaneIn.lean`](../Chiral/PlaneIn.lean) | 80 | Plane bond products in the physical input of the local response |
| [`Chiral/PlaneJet.lean`](../Chiral/PlaneJet.lean) | 85 | Common limit for two local Clifford derivatives |
| [`Chiral/PlaneLegs.lean`](../Chiral/PlaneLegs.lean) | 94 | Clifford pairing of opposite wave vectors and control of the null space |
| [`Chiral/PlaneLimit.lean`](../Chiral/PlaneLimit.lean) | 84 | A common limit, uniform in the choice of star and vacuum |
| [`Chiral/PlaneLinks.lean`](../Chiral/PlaneLinks.lean) | 72 | Local spin words are charged or equal a product of bonds with a fixed phase |
| [`Chiral/PlaneLive.lean`](../Chiral/PlaneLive.lean) | 84 | Nonvacuity, uniform thresholds and uniqueness for the joint plane limit |
| [`Chiral/PlaneLocal.lean`](../Chiral/PlaneLocal.lean) | 70 | Common physical vacuum limit of every finite Pauli product |
| [`Chiral/PlaneMask.lean`](../Chiral/PlaneMask.lean) | 99 | Integrating the mask on the plane |
| [`Chiral/PlaneMonomial.lean`](../Chiral/PlaneMonomial.lean) | 74 | Vacuum limits for all oriented Clifford monomials |
| [`Chiral/PlaneMoves.lean`](../Chiral/PlaneMoves.lean) | 73 | The dual obstruction to reducing a finite spin word to bonds |
| [`Chiral/PlaneOffset.lean`](../Chiral/PlaneOffset.lean) | 87 | Extracting the unit-modulus base phase of each external wave |
| [`Chiral/PlaneOrient.lean`](../Chiral/PlaneOrient.lean) | 76 | An oriented Majorana frame compatible with every local bond |
| [`Chiral/PlanePacket.lean`](../Chiral/PlanePacket.lean) | 106 | A closed family of wave packets under free commutation |
| [`Chiral/PlanePair.lean`](../Chiral/PlanePair.lean) | 101 | Exact radial reduction of contractions involving different arms |
| [`Chiral/PlanePoint.lean`](../Chiral/PlanePoint.lean) | 106 | An unbounded family of all periodic reference vacua and stars |
| [`Chiral/PlanePowerLimit.lean`](../Chiral/PlanePowerLimit.lean) | 70 | A common oriented limit for each fixed power of the zero-mass Hamiltonian |
| [`Chiral/PlanePowers.lean`](../Chiral/PlanePowers.lean) | 64 | Positive binomial majorants for a short segment of a plane wave |
| [`Chiral/PlaneRadial.lean`](../Chiral/PlaneRadial.lean) | 95 | Convergence of every moment without a gap or a zero-mode convention |
| [`Chiral/PlaneRadius.lean`](../Chiral/PlaneRadius.lean) | 64 | A fixed plane patch stays away from the auxiliary spin string |
| [`Chiral/PlaneRay.lean`](../Chiral/PlaneRay.lean) | 93 | Removal of the auxiliary spectral shift on the physical edge |
| [`Chiral/PlaneRealPoly.lean`](../Chiral/PlaneRealPoly.lean) | 75 | Real approximating polynomials and stability under the mass perturbation |
| [`Chiral/PlaneRec.lean`](../Chiral/PlaneRec.lean) | 98 | Wick contraction on a spin vacuum with optional occupation at zero energy |
| [`Chiral/PlaneResponse.lean`](../Chiral/PlaneResponse.lean) | 75 | Uniform convergence of the two spin readouts at the isotropic Dirac points |
| [`Chiral/PlaneRight.lean`](../Chiral/PlaneRight.lean) | 70 | Vacuum integration by parts with an explicit central-band error |
| [`Chiral/PlaneSample.lean`](../Chiral/PlaneSample.lean) | 113 | Simultaneous large-volume and zero-mass filter for physical vacuum states |
| [`Chiral/PlaneSand.lean`](../Chiral/PlaneSand.lean) | 59 | Common limits with auxiliary Clifford factors on both sides |
| [`Chiral/PlaneShift.lean`](../Chiral/PlaneShift.lean) | 74 | A fixed free resolvent preserving each degree bound |
| [`Chiral/PlaneSpan.lean`](../Chiral/PlaneSpan.lean) | 84 | Finite linear combinations of words on the vacuum, with a degree and cost |
| [`Chiral/PlaneSquare.lean`](../Chiral/PlaneSquare.lean) | 93 | Integer boxes and the actual unwrapped nodal coordinates on a torus |
| [`Chiral/PlaneStable.lean`](../Chiral/PlaneStable.lean) | 123 | An algebra acting on the closed space of vacuum columns |
| [`Chiral/PlaneStalk.lean`](../Chiral/PlaneStalk.lean) | 71 | Bonds from the untwisted local Clifford coordinates on a planar patch |
| [`Chiral/PlaneThread.lean`](../Chiral/PlaneThread.lean) | 85 | Removing twists along signed integer displacements from a marked cell |
| [`Chiral/PlaneTone.lean`](../Chiral/PlaneTone.lean) | 63 | Four external waves in oriented coordinates |
| [`Chiral/PlaneValue.lean`](../Chiral/PlaneValue.lean) | 100 | Thermodynamic limit of the physical third-order response |
| [`Chiral/PlaneView.lean`](../Chiral/PlaneView.lean) | 69 | Pointed finite tori in either orientation |
| [`Chiral/PlaneWick.lean`](../Chiral/PlaneWick.lean) | 104 | Common limits for mixed vacuum expectations of arbitrary degree |
| [`Chiral/PlaneWord.lean`](../Chiral/PlaneWord.lean) | 82 | Finite Wick reduction with a varying density matrix |
| [`Chiral/PlaneWordZero.lean`](../Chiral/PlaneWordZero.lean) | 86 | A phase uniform in the marked cell and the orientation |
| [`Chiral/Pockets.lean`](../Chiral/Pockets.lean) | 71 | Exact separation on one sublattice and in one cone |
| [`Chiral/Polar.lean`](../Chiral/Polar.lean) | 68 | Polarization on the three spin axes |
| [`Chiral/PolarBlock.lean`](../Chiral/PolarBlock.lean) | 72 | Exact star compression before taking the massless limit |
| [`Chiral/PolarGrade.lean`](../Chiral/PolarGrade.lean) | 75 | Flux grades of the filtered multilinear terms |
| [`Chiral/PolarLeg.lean`](../Chiral/PolarLeg.lean) | 105 | Positive energy splitting of the centered spin modes |
| [`Chiral/PolarLinear.lean`](../Chiral/PolarLinear.lean) | 99 | Real multilinearity and finite sums for the polarized filters |
| [`Chiral/PolyChart.lean`](../Chiral/PolyChart.lean) | 87 | Operator norm lift of scalar approximants with no matrix-size penalty |
| [`Chiral/PolyTail.lean`](../Chiral/PolyTail.lean) | 100 | Uniform polynomial accuracy from finite moments of a Fourier transform |
| [`Chiral/PowerLift.lean`](../Chiral/PowerLift.lean) | 75 | Two volume-independent estimates for the input to the next frequency filter |
| [`Chiral/PowerPlan.lean`](../Chiral/PowerPlan.lean) | 104 | A finite hierarchy of energies and lengths |
| [`Chiral/PowerSlack.lean`](../Chiral/PowerSlack.lean) | 56 | Trading a single power of length for any fixed number of moments |
| [`Chiral/PowerWeight.lean`](../Chiral/PowerWeight.lean) | 81 | Short time bounds for interactions with all polynomial moments |
| [`Chiral/Price.lean`](../Chiral/Price.lean) | 82 | Sharp local relative control of the Gram metric by a reversed edge |
| [`Chiral/Primitive.lean`](../Chiral/Primitive.lean) | 58 | Exact scalar time integral for the inverse frequency factor |
| [`Chiral/Probe.lean`](../Chiral/Probe.lean) | 79 | Pauli averages on balls and a covering estimate for local commutators |
| [`Chiral/ProbeBound.lean`](../Chiral/ProbeBound.lean) | 69 | Uniform control of all translates of a large ball |
| [`Chiral/ProbeBracket.lean`](../Chiral/ProbeBracket.lean) | 64 | The part of a local commutator seen by an overlapping ball |
| [`Chiral/ProfileRoad.lean`](../Chiral/ProfileRoad.lean) | 79 | Spin spectra and covariance along spatially stopped paths |
| [`Chiral/ProfileSheets.lean`](../Chiral/ProfileSheets.lean) | 59 | A single occupied line for inhomogeneous spin paths |
| [`Chiral/ProfileTransport.lean`](../Chiral/ProfileTransport.lean) | 79 | Two-sided quasi-locality for a path stopped independently in every cell |
| [`Chiral/ProjectedVariance.lean`](../Chiral/ProjectedVariance.lean) | 68 | Variance of the part of a local excitation that stays in the band |
| [`Chiral/Propagation.lean`](../Chiral/Propagation.lean) | 113 | Finite propagation of the sign polynomial from rows alone |
| [`Chiral/Protected.lean`](../Chiral/Protected.lean) | 86 | The low eigenspaces are unchanged by a relatively small term vanishing there |
| [`Chiral/Pull.lean`](../Chiral/Pull.lean) | 93 | Pulling both intermediate states back by the central Pauli matrix |
| [`Chiral/PulledInverse.lean`](../Chiral/PulledInverse.lean) | 89 | The positive shifted inverse in zero flux |
| [`Chiral/PureChern.lean`](../Chiral/PureChern.lean) | 63 | The coupled weak-field phase for every direction off the coordinate planes |
| [`Chiral/PureDirection.lean`](../Chiral/PureDirection.lean) | 76 | A uniform angular lower bound for any fixed direction off the three planes |
| [`Chiral/PureSize.lean`](../Chiral/PureSize.lean) | 92 | Pure field of arbitrary direction with simultaneous Heisenberg exchange |
| [`Chiral/PureSlice.lean`](../Chiral/PureSlice.lean) | 99 | Operator-valued vacuum expectation on the auxiliary copy |
| [`Chiral/PureSpin.lean`](../Chiral/PureSpin.lean) | 67 | Physical pure-field rate, uniform on directions separated from the coordinate planes |
| [`Chiral/Radial.lean`](../Chiral/Radial.lean) | 85 | Normalized vacuum moments of all degrees on the periodic honeycomb |
| [`Chiral/RailBond.lean`](../Chiral/RailBond.lean) | 95 | Physical bond identities after unwinding and the common vacuum floor |
| [`Chiral/RailInverse.lean`](../Chiral/RailInverse.lean) | 85 | Restriction of the physical one-flux-pair inverse to the same loop sector |
| [`Chiral/Rapid.lean`](../Chiral/Rapid.lean) | 89 | Moment norms for arbitrary finite sums of interaction layers |
| [`Chiral/RapidCells.lean`](../Chiral/RapidCells.lean) | 78 | Hermitian cell decomposition of a fixed-order rapid interaction |
| [`Chiral/RawLocal.lean`](../Chiral/RawLocal.lean) | 105 | Cellwise estimates for the uncompressed second and third order filters |
| [`Chiral/RawMatch.lean`](../Chiral/RawMatch.lean) | 76 | Cancellation of all the second and third order counterterms before averaging |
| [`Chiral/Reach.lean`](../Chiral/Reach.lean) | 87 | A common polynomial cone for compositions and subdivisions of time |
| [`Chiral/ReachCut.lean`](../Chiral/ReachCut.lean) | 78 | From cones with an initial radius to single-center estimates |
| [`Chiral/Ready.lean`](../Chiral/Ready.lean) | 81 | A common budget for the short evolution, the filter and its generator |
| [`Chiral/RealDisk.lean`](../Chiral/RealDisk.lean) | 79 | Normalization of every row of a nonzero real flat spectral projection |
| [`Chiral/RealEnergy.lean`](../Chiral/RealEnergy.lean) | 75 | Real energies below the perturbed third level |
| [`Chiral/RealSpace.lean`](../Chiral/RealSpace.lean) | 90 | A real-space Dirac equation for a family of odd legs on the honeycomb |
| [`Chiral/RealWaves.lean`](../Chiral/RealWaves.lean) | 81 | Real linear combinations of the physical Pauli legs |
| [`Chiral/RebaseGrid.lean`](../Chiral/RebaseGrid.lean) | 67 | Rebasing the three hopping terms by exact permutations of the periodic grid |
| [`Chiral/Reduced.lean`](../Chiral/Reduced.lean) | 91 | A reduced real resolvent on the microscopic spin space |
| [`Chiral/Reduction.lean`](../Chiral/Reduction.lean) | 108 | Reduction on a support through one-particle columns |
| [`Chiral/Reference.lean`](../Chiral/Reference.lean) | 147 | Reference parity in every physical flat sector |
| [`Chiral/Regions.lean`](../Chiral/Regions.lean) | 83 | Torus volume bounds and approximation on a cell ball |
| [`Chiral/Remove.lean`](../Chiral/Remove.lean) | 118 | Removing the first order response in a fixed window through zero chirality |
| [`Chiral/RemoveTail.lean`](../Chiral/RemoveTail.lean) | 69 | Absorbing the last scalar error through exact annihilation of a low-energy subspace |
| [`Chiral/RepresentationLaws.lean`](../Chiral/RepresentationLaws.lean) | 87 | The cyclic representation respects all local spin identities and adjoints |
| [`Chiral/Residual.lean`](../Chiral/Residual.lean) | 74 | Transferring both full residuals to the angular coefficient |
| [`Chiral/Resolvent.lean`](../Chiral/Resolvent.lean) | 110 | Exact symmetry and finite differences of the spin resolvent |
| [`Chiral/ResponseMotion.lean`](../Chiral/ResponseMotion.lean) | 69 | Lipschitz continuity of plane responses under joint changes |
| [`Chiral/Reversal.lean`](../Chiral/Reversal.lean) | 134 | The index-one obstruction in the periodic sector |
| [`Chiral/RibbonAction.lean`](../Chiral/RibbonAction.lean) | 52 | Column formulas for the two Ising generators |
| [`Chiral/RibbonAdjust.lean`](../Chiral/RibbonAdjust.lean) | 68 | An operator-norm correction to exact band preservation |
| [`Chiral/RibbonBand.lean`](../Chiral/RibbonBand.lean) | 70 | Ising strip algebra at the microscopic spin endpoint |
| [`Chiral/RibbonBasis.lean`](../Chiral/RibbonBasis.lean) | 76 | Common phases of an ordered vacuum triple |
| [`Chiral/RibbonBridge.lean`](../Chiral/RibbonBridge.lean) | 98 | A transfer with uniformly small leakage from the reference band |
| [`Chiral/RibbonCarry.lean`](../Chiral/RibbonCarry.lean) | 80 | One pair of spin matrices for all inverse powers of system size |
| [`Chiral/RibbonColumns.lean`](../Chiral/RibbonColumns.lean) | 82 | A linear family of purifying columns |
| [`Chiral/RibbonCommon.lean`](../Chiral/RibbonCommon.lean) | 60 | Equal longitudinal signs and opposite transverse signs |
| [`Chiral/RibbonCore.lean`](../Chiral/RibbonCore.lean) | 81 | A strip contraction exchanging the physical pair |
| [`Chiral/RibbonDecay.lean`](../Chiral/RibbonDecay.lean) | 67 | Uniform polynomial bounds for strip errors |
| [`Chiral/RibbonDress.lean`](../Chiral/RibbonDress.lean) | 69 | Localizing transported strip operators |
| [`Chiral/RibbonEnergy.lean`](../Chiral/RibbonEnergy.lean) | 65 | Small excitation energy in the forward direction |
| [`Chiral/RibbonError.lean`](../Chiral/RibbonError.lean) | 67 | A common bound for the forward error, leakage, and reverse error |
| [`Chiral/RibbonFit.lean`](../Chiral/RibbonFit.lean) | 82 | Orthogonal projection onto the space of purifying columns |
| [`Chiral/RibbonFusion.lean`](../Chiral/RibbonFusion.lean) | 82 | Ising fusion relations and a nonzero anticommuting pair |
| [`Chiral/RibbonIsing.lean`](../Chiral/RibbonIsing.lean) | 70 | Exact band algebra and the Ising overlap matrix |
| [`Chiral/RibbonJoint.lean`](../Chiral/RibbonJoint.lean) | 86 | Simultaneous phase choices for both noncontractible directions |
| [`Chiral/RibbonLeak.lean`](../Chiral/RibbonLeak.lean) | 55 | Leakage from the isolated band controlled by a local commutator |
| [`Chiral/RibbonLogical.lean`](../Chiral/RibbonLogical.lean) | 90 | The faithful three by three matrix algebra in the spin band |
| [`Chiral/RibbonMap.lean`](../Chiral/RibbonMap.lean) | 108 | A contractive intertwiner from domination of exterior expectations |
| [`Chiral/RibbonMeans.lean`](../Chiral/RibbonMeans.lean) | 74 | Uniform indistinguishability outside a strip in a fixed longitudinal sector |
| [`Chiral/RibbonNorm.lean`](../Chiral/RibbonNorm.lean) | 74 | Operator-norm approximation to both exact band actions |
| [`Chiral/RibbonOperator.lean`](../Chiral/RibbonOperator.lean) | 60 | Logical columns and operator norm on the full spin band |
| [`Chiral/RibbonOrder.lean`](../Chiral/RibbonOrder.lean) | 68 | Ordering by physical signs in the two lattice directions |
| [`Chiral/RibbonOverlap.lean`](../Chiral/RibbonOverlap.lean) | 53 | Exact overlap of the joint eigenbases on the crossing strips |
| [`Chiral/RibbonPair.lean`](../Chiral/RibbonPair.lean) | 60 | Compression to the pair with equal longitudinal holonomy |
| [`Chiral/RibbonParity.lean`](../Chiral/RibbonParity.lean) | 77 | The longitudinal fermion loop and its two spin sectors |
| [`Chiral/RibbonPath.lean`](../Chiral/RibbonPath.lean) | 89 | Connecting every site of a strip by a spin path inside it |
| [`Chiral/RibbonPolar.lean`](../Chiral/RibbonPolar.lean) | 108 | Phases for a self-adjoint strip transfer |
| [`Chiral/RibbonPositive.lean`](../Chiral/RibbonPositive.lean) | 74 | The trace cost of dominating a signed functional on a matrix algebra |
| [`Chiral/RibbonPure.lean`](../Chiral/RibbonPure.lean) | 73 | Normalized kets in arbitrary rank-one spin projections |
| [`Chiral/RibbonReverse.lean`](../Chiral/RibbonReverse.lean) | 86 | Recovery of the off-diagonal matrix element from the low-band weight |
| [`Chiral/RibbonScales.lean`](../Chiral/RibbonScales.lean) | 83 | Square-root strip widths on arbitrarily large tori |
| [`Chiral/RibbonSeam.lean`](../Chiral/RibbonSeam.lean) | 82 | A single holonomy change is invisible away from its transverse strip |
| [`Chiral/RibbonSpin.lean`](../Chiral/RibbonSpin.lean) | 57 | Two thin spin strips on any transported vacuum triple |
| [`Chiral/RibbonState.lean`](../Chiral/RibbonState.lean) | 78 | Auxiliary vector columns for the positive part of a difference of states |
| [`Chiral/RibbonSupport.lean`](../Chiral/RibbonSupport.lean) | 82 | Support of a commutator with the microscopic Hamiltonian |
| [`Chiral/RibbonTheorem.lean`](../Chiral/RibbonTheorem.lean) | 50 | Fusion and crossing on spin strips in Theorem I |
| [`Chiral/RibbonTrace.lean`](../Chiral/RibbonTrace.lean) | 79 | Trace duality for erasing a prescribed set of spins |
| [`Chiral/RibbonTransfer.lean`](../Chiral/RibbonTransfer.lean) | 68 | Transfer between two pure spin states inside a prescribed region |
| [`Chiral/RibbonUnitary.lean`](../Chiral/RibbonUnitary.lean) | 69 | Transporting all three rays and their relative phases |
| [`Chiral/RibbonVector.lean`](../Chiral/RibbonVector.lean) | 64 | Spin matrix elements and vector norms on the three rays |
| [`Chiral/RibbonZone.lean`](../Chiral/RibbonZone.lean) | 82 | Spin support on a periodic strip and along its transverse cuts |
| [`Chiral/RoadSheets.lean`](../Chiral/RoadSheets.lean) | 66 | Exact fermionic observables throughout the physical spin path |
| [`Chiral/Room.lean`](../Chiral/Room.lean) | 62 | Explicit volume conditions, imposed only after fixing the coupling and energy scales |
| [`Chiral/RootBarrier.lean`](../Chiral/RootBarrier.lean) | 78 | A two-sided uniform Taylor estimate, including the spectral endpoint |
| [`Chiral/RootLimit.lean`](../Chiral/RootLimit.lean) | 69 | The common local state of the massive reference vacua |
| [`Chiral/RootPolynomial.lean`](../Chiral/RootPolynomial.lean) | 104 | Exact Euler defect of the truncated square root |
| [`Chiral/RootedTests.lean`](../Chiral/RootedTests.lean) | 77 | Common local tests from the actual three physical vacuum states |
| [`Chiral/Rotation.lean`](../Chiral/Rotation.lean) | 126 | A local derivative bound controlled only by restricted two-point data |
| [`Chiral/RoundBill.lean`](../Chiral/RoundBill.lean) | 76 | Numerical conditions for a single inductive step |
| [`Chiral/RoundCenter.lean`](../Chiral/RoundCenter.lean) | 64 | One-centre matching with a common power budget |
| [`Chiral/RoundData.lean`](../Chiral/RoundData.lean) | 70 | Exact equivalence modulo scalar shifts and the data passed between scales |
| [`Chiral/RoundMass.lean`](../Chiral/RoundMass.lean) | 121 | Integer scale selected by the leading mass independently of the volume |
| [`Chiral/RoundStep.lean`](../Chiral/RoundStep.lean) | 68 | Closure of a full filtered step, including both propagation estimates |
| [`Chiral/Route.lean`](../Chiral/Route.lean) | 79 | Local transport along a finite-volume path with a uniform spectral gap |
| [`Chiral/RouteDecay.lean`](../Chiral/RouteDecay.lean) | 72 | Absorbing all volume factors at a fixed fraction of the side length |
| [`Chiral/RouteLocal.lean`](../Chiral/RouteLocal.lean) | 80 | Exponential local estimates from spatially split gapped paths |
| [`Chiral/RouteRamp.lean`](../Chiral/RouteRamp.lean) | 85 | Two Lipschitz spatial profiles for transport from the reference Hamiltonian |
| [`Chiral/RouteTransfer.lean`](../Chiral/RouteTransfer.lean) | 93 | Transport of compressed observables along a near and a far segment |
| [`Chiral/RowBandwidth.lean`](../Chiral/RowBandwidth.lean) | 81 | Norm of a row after restriction to a frequency band |
| [`Chiral/RowControl.lean`](../Chiral/RowControl.lean) | 98 | Row estimates from the meeting of two finite supports |
| [`Chiral/RowCost.lean`](../Chiral/RowCost.lean) | 76 | Dimension-free bounds and annihilation for individual Clifford rows |
| [`Chiral/RowFilter.lean`](../Chiral/RowFilter.lean) | 104 | Multipliers with distinct bounds on internal, separated and far transitions |
| [`Chiral/RowJet.lean`](../Chiral/RowJet.lean) | 61 | All repeated commutators of a fermionic row with its one-particle energy |
| [`Chiral/RowParity.lean`](../Chiral/RowParity.lean) | 66 | A normalized real Majorana row flips parity and nearly commutes with an interior observable |
| [`Chiral/RunTaylor.lean`](../Chiral/RunTaylor.lean) | 75 | Short-time propagation bound by a normalized operator polynomial |
| [`Chiral/SamePath.lean`](../Chiral/SamePath.lean) | 95 | Comparing all prefixes of the spin paths on a common sector |
| [`Chiral/ScalarSavings.lean`](../Chiral/ScalarSavings.lean) | 66 | Uniform choice of the large parameter for smooth and energy errors |
| [`Chiral/Seam.lean`](../Chiral/Seam.lean) | 142 | Displacing and combining the two physical boundary twists |
| [`Chiral/SeamEnergy.lean`](../Chiral/SeamEnergy.lean) | 74 | Identifying the dressed signed hopping with the physical periodic gauge |
| [`Chiral/SecondRemainder.lean`](../Chiral/SecondRemainder.lean) | 67 | Exact filtered conjugation and a Hermitian remainder at each centre |
| [`Chiral/SectorEnergy.lean`](../Chiral/SectorEnergy.lean) | 111 | Uniform energy estimates sector by sector in the physical spin space |
| [`Chiral/SeedBounds.lean`](../Chiral/SeedBounds.lean) | 95 | Uniform local bounds for the four elementary insertions |
| [`Chiral/SeedFirst.lean`](../Chiral/SeedFirst.lean) | 96 | Uniform size and flux cancellation before applying the first filter |
| [`Chiral/SeedSelection.lean`](../Chiral/SeedSelection.lean) | 89 | Flux selection at a fixed anchor including exchange |
| [`Chiral/SeedTune.lean`](../Chiral/SeedTune.lean) | 110 | The two exchange shifts and a single odd mass correction |
| [`Chiral/SegmentReady.lean`](../Chiral/SegmentReady.lean) | 71 | Build the interpolation estimates from the previous cone and two explicit scale steps |
| [`Chiral/Selected.lean`](../Chiral/Selected.lean) | 128 | Keeping the cost of discarded directions linear under one more differentiation |
| [`Chiral/Setting.lean`](../Chiral/Setting.lean) | 135 | The microscopic path with both exchange shifts and the odd mass |
| [`Chiral/SettingCost.lean`](../Chiral/SettingCost.lean) | 124 | Uniform quadratic and cubic bounds for the entire drive correction |
| [`Chiral/SettingPath.lean`](../Chiral/SettingPath.lean) | 74 | Exact identity for the full microscopic drive at every cell time |
| [`Chiral/SettingSymmetry.lean`](../Chiral/SettingSymmetry.lean) | 93 | Hermitian cells, and exact commutation of the correction with the flux projection |
| [`Chiral/SheetMotion.lean`](../Chiral/SheetMotion.lean) | 124 | Motion of a two-band projector with only one denominator |
| [`Chiral/ShellCost.lean`](../Chiral/ShellCost.lean) | 115 | Combined flux and high-mode cost in the full spin system |
| [`Chiral/ShellPrice.lean`](../Chiral/ShellPrice.lean) | 106 | A volume-independent budget on all shells at once |
| [`Chiral/ShellRelative.lean`](../Chiral/ShellRelative.lean) | 84 | An explicit relative bound with a last-window error vanishing in volume |
| [`Chiral/ShellScales.lean`](../Chiral/ShellScales.lean) | 65 | Locality and Taylor orders along an accelerating sequence of windows |
| [`Chiral/ShellSeries.lean`](../Chiral/ShellSeries.lean) | 97 | Geometric summation of the localized relative errors |
| [`Chiral/ShellSlice.lean`](../Chiral/ShellSlice.lean) | 87 | Local emptiness in each physical spin sector |
| [`Chiral/ShellSum.lean`](../Chiral/ShellSum.lean) | 87 | Summing volume-independent changes shell by shell |
| [`Chiral/ShiftReading.lean`](../Chiral/ShiftReading.lean) | 48 | Recentring a reading and comparing plane distances |
| [`Chiral/ShiftWalk.lean`](../Chiral/ShiftWalk.lean) | 92 | Changing from the band moments to the complementary moments by a polynomial identity |
| [`Chiral/ShiftWords.lean`](../Chiral/ShiftWords.lean) | 80 | Local spin expressions at translated plane sites |
| [`Chiral/ShortWave.lean`](../Chiral/ShortWave.lean) | 65 | Taylor approximation on a time interval of length proportional to the degree |
| [`Chiral/SignMatrix.lean`](../Chiral/SignMatrix.lean) | 115 | Paired spectral calculus for the finite propagation approximation |
| [`Chiral/SignPoly.lean`](../Chiral/SignPoly.lean) | 79 | An odd polynomial approximating the sign on paired bands |
| [`Chiral/SignalCone.lean`](../Chiral/SignalCone.lean) | 69 | Detecting the mass condition from a subsequence of measured contrasts |
| [`Chiral/SignalContrast.lean`](../Chiral/SignalContrast.lean) | 56 | A signed estimate even when the unprobed leading mass vanishes |
| [`Chiral/SignalError.lean`](../Chiral/SignalError.lean) | 62 | From the relative fourth-gap error at a probe to a signed energy bound |
| [`Chiral/SignalInput.lean`](../Chiral/SignalInput.lean) | 70 | Moving both probe Hamiltonians uniformly away from cancellation |
| [`Chiral/SignalLimit.lean`](../Chiral/SignalLimit.lean) | 50 | Ordered recovery of the microscopic cubic coefficient from two probes |
| [`Chiral/SignalModel.lean`](../Chiral/SignalModel.lean) | 37 | The product of three field components at fixed magnetic amplitude |
| [`Chiral/SignalPhase.lean`](../Chiral/SignalPhase.lean) | 63 | Chern orientation and gap calibration from two spin spectra |
| [`Chiral/SignalPowers.lean`](../Chiral/SignalPowers.lean) | 48 | Choosing the error exponent and the common small-coupling threshold |
| [`Chiral/SignalPrecision.lean`](../Chiral/SignalPrecision.lean) | 62 | Error propagation for a measured difference of fourth gaps |
| [`Chiral/SignalReadout.lean`](../Chiral/SignalReadout.lean) | 75 | Orientation from two finite-volume observations with specified error |
| [`Chiral/SignalRecovery.lean`](../Chiral/SignalRecovery.lean) | 59 | A signed estimator of the response including exact leading cancellation |
| [`Chiral/SignalResolution.lean`](../Chiral/SignalResolution.lean) | 52 | Measurement tolerance at a fixed even size |
| [`Chiral/SignalScale.lean`](../Chiral/SignalScale.lean) | 58 | A cubic upper bound uniform on all input directions |
| [`Chiral/SignalSign.lean`](../Chiral/SignalSign.lean) | 65 | Recover the orientation and compare the measured absolute gap |
| [`Chiral/SignedAverage.lean`](../Chiral/SignedAverage.lean) | 82 | Gauge-independent contraction at signed offsets |
| [`Chiral/SilentBlue.lean`](../Chiral/SilentBlue.lean) | 68 | Determinant of the real-to-complex change of waves |
| [`Chiral/SilentBound.lean`](../Chiral/SilentBound.lean) | 74 | Continuity of all-site readouts in a rapidly small remainder |
| [`Chiral/SilentBox.lean`](../Chiral/SilentBox.lean) | 87 | Exact matching of the two readouts on a ball of radius below half the period |
| [`Chiral/SilentColor.lean`](../Chiral/SilentColor.lean) | 90 | Real period-three probe coordinates for the two Dirac phases |
| [`Chiral/SilentCut.lean`](../Chiral/SilentCut.lean) | 105 | Isolating a far A site leaves an exact silent mode on the spin sector |
| [`Chiral/SilentFan.lean`](../Chiral/SilentFan.lean) | 113 | The extension commutes with the entire star and with the severed Hamiltonian |
| [`Chiral/SilentLimit.lean`](../Chiral/SilentLimit.lean) | 113 | The orbital readout converges to the diagonal of the plane response |
| [`Chiral/SilentMatch.lean`](../Chiral/SilentMatch.lean) | 91 | From a projected microscopic star identity to its nodal mass |
| [`Chiral/SilentMeter.lean`](../Chiral/SilentMeter.lean) | 96 | The real arm probes and their compressed matrix elements |
| [`Chiral/SilentOrbit.lean`](../Chiral/SilentOrbit.lean) | 97 | Cofinal sequence of periodic physical vacua and a normalized silent wave |
| [`Chiral/SilentPair.lean`](../Chiral/SilentPair.lean) | 75 | Graded and physical derivatives agree exactly for an extension by an orthogonal mode |
| [`Chiral/SilentPattern.lean`](../Chiral/SilentPattern.lean) | 78 | The same period-three wave vanishes at the reference star and at the far star |
| [`Chiral/SilentRead.lean`](../Chiral/SilentRead.lean) | 108 | Exact physical readout and the two real probe waves of the translated nodal test |
| [`Chiral/SilentSpread.lean`](../Chiral/SilentSpread.lean) | 85 | Extension through the three flux pairs incident at the star center |
| [`Chiral/SilentSum.lean`](../Chiral/SilentSum.lean) | 78 | All-site formula for a real physical jet |
| [`Chiral/SingleProduct.lean`](../Chiral/SingleProduct.lean) | 82 | Multiplication and change of center for single envelopes |
| [`Chiral/SitePath.lean`](../Chiral/SitePath.lean) | 80 | A family of microscopic terms with a Lipschitz coupling in each cell |
| [`Chiral/SixthTail.lean`](../Chiral/SixthTail.lean) | 62 | Six powers of spatial localization suffice for the shell sum |
| [`Chiral/Skew.lean`](../Chiral/Skew.lean) | 53 | Transpose symmetry of the Hermitian Majorana matrix |
| [`Chiral/Slice.lean`](../Chiral/Slice.lean) | 90 | A vacuum and a uniform lower estimate for each spin-loop sector |
| [`Chiral/SliceColumns.lean`](../Chiral/SliceColumns.lean) | 71 | From single-sector column bounds to a norm bound on all undetected states |
| [`Chiral/SliceHigh.lean`](../Chiral/SliceHigh.lean) | 64 | The physical vacuum in a flat sector kills the high-frequency rows |
| [`Chiral/SlopeBand.lean`](../Chiral/SlopeBand.lean) | 55 | Uniform quantitative fourth-gap bounds with varying exchange ratios |
| [`Chiral/SlopeWindow.lean`](../Chiral/SlopeWindow.lean) | 73 | A single open exchange window with uniform slack in both numerical bounds |
| [`Chiral/SlowTheorem.lean`](../Chiral/SlowTheorem.lean) | 58 | The spatial gap directly from the physical coupling inequalities |
| [`Chiral/SmallColumn.lean`](../Chiral/SmallColumn.lean) | 86 | A quantitative undetected-column bound using only physical low-energy cancellation |
| [`Chiral/SmallDrive.lean`](../Chiral/SmallDrive.lean) | 54 | Power law for slow drives without an auxiliary scale in the statement |
| [`Chiral/SmallExponential.lean`](../Chiral/SmallExponential.lean) | 84 | Uniform first-order expansion of small anti-Hermitian increments |
| [`Chiral/SmallStep.lean`](../Chiral/SmallStep.lean) | 69 | Uniform budgets for changes confined to a prescribed region |
| [`Chiral/SmoothCut.lean`](../Chiral/SmoothCut.lean) | 88 | A smooth frequency cutoff and the exact commutator equation |
| [`Chiral/SoftClose.lean`](../Chiral/SoftClose.lean) | 83 | Exact matching on a spin energy interval by a localized correction |
| [`Chiral/SoftFlip.lean`](../Chiral/SoftFlip.lean) | 71 | Construction of an almost invisible parity reversal of low excitation energy |
| [`Chiral/SoftLift.lean`](../Chiral/SoftLift.lean) | 74 | A localized spin representative which agrees up to a real scalar |
| [`Chiral/SoftSectors.lean`](../Chiral/SoftSectors.lean) | 110 | Reassembling low-energy compressions with the same error in all sectors |
| [`Chiral/SoftSpin.lean`](../Chiral/SoftSpin.lean) | 86 | Soft channel on the physical spin corner of a nonperiodic sector |
| [`Chiral/SoftTransfer.lean`](../Chiral/SoftTransfer.lean) | 62 | Transfer of an undetected norm column in an arbitrary flux background to the soft modes of one flat sector |
| [`Chiral/Spatial.lean`](../Chiral/Spatial.lean) | 60 | Turning on the interior and exterior of a torus separately |
| [`Chiral/SpatialBand.lean`](../Chiral/SpatialBand.lean) | 74 | Band width and local measurements for every physical profile |
| [`Chiral/SpatialBound.lean`](../Chiral/SpatialBound.lean) | 75 | Exponential band width and local scalar action from slow spatial profiles |
| [`Chiral/SpatialDecay.lean`](../Chiral/SpatialDecay.lean) | 67 | Uniform rates and constants for the physical spin path |
| [`Chiral/SpatialPhase.lean`](../Chiral/SpatialPhase.lean) | 63 | The chiral spin phase along all admissible profiles |
| [`Chiral/SpatialResults.lean`](../Chiral/SpatialResults.lean) | 79 | The spatial theorem with both physical choices of leading mass |
| [`Chiral/Spectator.lean`](../Chiral/Spectator.lean) | 92 | An even representation using a single orthogonal spectator mode |
| [`Chiral/SpherePower.lean`](../Chiral/SpherePower.lean) | 98 | The four powers consumed passing from site bounds to ball tails |
| [`Chiral/Spin.lean`](../Chiral/Spin.lean) | 1205 | Pauli matrices and physical fluxes |
| [`Chiral/SpinCenter.lean`](../Chiral/SpinCenter.lean) | 90 | The commutant of the one-site X and Z operators on spin space |
| [`Chiral/SpinChannel.lean`](../Chiral/SpinChannel.lean) | 75 | Low columns and fourth order cancellation in spin variables |
| [`Chiral/SpinChannels.lean`](../Chiral/SpinChannels.lean) | 100 | The two cyclic channels on the actual periodic spin space |
| [`Chiral/SpinCorrelation.lean`](../Chiral/SpinCorrelation.lean) | 94 | Finite-range spin correlations for every density matrix in zero flux |
| [`Chiral/SpinCut.lean`](../Chiral/SpinCut.lean) | 71 | High-energy subspace for spectral division, with no gap assumptions |
| [`Chiral/SpinExpr.lean`](../Chiral/SpinExpr.lean) | 77 | Finite spin expressions at fixed integer displacements |
| [`Chiral/SpinFibre.lean`](../Chiral/SpinFibre.lean) | 78 | The graded vacuum and localized spin inputs in every nonempty ground sector |
| [`Chiral/SpinFilter.lean`](../Chiral/SpinFilter.lean) | 99 | Exact double commutators in a physical low-energy spin block |
| [`Chiral/SpinFluctuation.lean`](../Chiral/SpinFluctuation.lean) | 65 | Matrix elements of the centered local vectors |
| [`Chiral/SpinIntensity.lean`](../Chiral/SpinIntensity.lean) | 54 | Positivity of the connected static structure factor at every momentum |
| [`Chiral/SpinInverse.lean`](../Chiral/SpinInverse.lean) | 60 | Volume-uniform quantitative control of both physical star resolvents |
| [`Chiral/SpinLayer.lean`](../Chiral/SpinLayer.lean) | 80 | Interaction norm of the microscopic field, exchange and chirality terms |
| [`Chiral/SpinLift.lean`](../Chiral/SpinLift.lean) | 722 | Dressed paths, commuting spin loops and the central flux potential |
| [`Chiral/SpinMatter.lean`](../Chiral/SpinMatter.lean) | 122 | Exact physical spin representation of the chiral Majorana Hamiltonian |
| [`Chiral/SpinPacket.lean`](../Chiral/SpinPacket.lean) | 64 | Bulk plane waves tested on finite sets of spins |
| [`Chiral/SpinPair.lean`](../Chiral/SpinPair.lean) | 54 | Oriented even two-point function of the physical vacuum |
| [`Chiral/SpinPhase.lean`](../Chiral/SpinPhase.lean) | 79 | Three low states of the physical spin model throughout the cancellation regime |
| [`Chiral/SpinRatio.lean`](../Chiral/SpinRatio.lean) | 72 | Comparison on the spin vacuum of one local cubic coefficient with chirality |
| [`Chiral/SpinRepresentation.lean`](../Chiral/SpinRepresentation.lean) | 95 | Bounded left action of the local spin algebra on the completion |
| [`Chiral/SpinString.lean`](../Chiral/SpinString.lean) | 63 | Explicit spin strings in one fixed gauge on all three sheets |
| [`Chiral/SpinSumRule.lean`](../Chiral/SpinSumRule.lean) | 74 | A pointwise lower bound on the spin energy sum in each momentum |
| [`Chiral/SpinSymbol.lean`](../Chiral/SpinSymbol.lean) | 54 | Exact finite momentum-space data from transported physical string expectations |
| [`Chiral/SpinZero.lean`](../Chiral/SpinZero.lean) | 90 | Microscopic zero-mode response on the nonempty periodic vacuum block |
| [`Chiral/Split.lean`](../Chiral/Split.lean) | 106 | The complete second and third order matrices, including exchange |
| [`Chiral/SplitBand.lean`](../Chiral/SplitBand.lean) | 89 | A smooth partition into the two hard signs and a narrow central band |
| [`Chiral/Splitting.lean`](../Chiral/Splitting.lean) | 127 | Exponential splitting of the flat vacuum energies at fixed nonzero mass |
| [`Chiral/SpokeAccurate.lean`](../Chiral/SpokeAccurate.lean) | 108 | Uniform errors for each spin bond and their sum |
| [`Chiral/SpokeAdjoint.lean`](../Chiral/SpokeAdjoint.lean) | 3896 | Sparse adjoint vectors for the common and transverse channels |
| [`Chiral/SpokeAngles.lean`](../Chiral/SpokeAngles.lean) | 84 | The factor minus one half on distinct transverse rays |
| [`Chiral/SpokeArithmetic.lean`](../Chiral/SpokeArithmetic.lean) | 67 | Integer actions of the two-source system in the aligned basis |
| [`Chiral/SpokeAssembly.lean`](../Chiral/SpokeAssembly.lean) | 65 | Use a single pair of Jacobi bases on all three edges |
| [`Chiral/SpokeBranch.lean`](../Chiral/SpokeBranch.lean) | 76 | Actions and endpoint reconstruction in the radial variables |
| [`Chiral/SpokeCheckW.lean`](../Chiral/SpokeCheckW.lean) | 37 | Endpoint, support, divisibility and first primal certificate |
| [`Chiral/SpokeChecks.lean`](../Chiral/SpokeChecks.lean) | 36 | Second primal residual, both transposed residuals and metric pairing |
| [`Chiral/SpokeClose.lean`](../Chiral/SpokeClose.lean) | 67 | Perturbation bounds for certified primal and dual residuals |
| [`Chiral/SpokeControl.lean`](../Chiral/SpokeControl.lean) | 64 | From four residuals to the sharp interval with the full-sector resolvent |
| [`Chiral/SpokeCost.lean`](../Chiral/SpokeCost.lean) | 72 | Passing from finite columns to the physical price and metric |
| [`Chiral/SpokeCrest.lean`](../Chiral/SpokeCrest.lean) | 88 | Comparison with the untruncated common and transverse packets |
| [`Chiral/SpokeCross.lean`](../Chiral/SpokeCross.lean) | 61 | Exact cross-direction reduction for the primal and the linear error |
| [`Chiral/SpokeDot.lean`](../Chiral/SpokeDot.lean) | 91 | Sparse dot products without squaring the sum of differently scaled columns |
| [`Chiral/SpokeDual.lean`](../Chiral/SpokeDual.lean) | 60 | An exact two-source adjoint identity for an oriented pair |
| [`Chiral/SpokeEmpty.lean`](../Chiral/SpokeEmpty.lean) | 88 | Exact empty-channel property of kinetic and defect-resolvent columns |
| [`Chiral/SpokeEndpoint.lean`](../Chiral/SpokeEndpoint.lean) | 87 | Exact anticommutators at a physical endpoint, including the nodal remainder |
| [`Chiral/SpokeExpansion.lean`](../Chiral/SpokeExpansion.lean) | 83 | Oriented first variation of the three-edge Gram expression |
| [`Chiral/SpokeFit.lean`](../Chiral/SpokeFit.lean) | 61 | Unconditional interval for every large isotropic spin vacuum |
| [`Chiral/SpokeFrame.lean`](../Chiral/SpokeFrame.lean) | 85 | The same radial Jacobi system for all three physical edges |
| [`Chiral/SpokeGram.lean`](../Chiral/SpokeGram.lean) | 80 | Exact densities for common and transverse wave packets |
| [`Chiral/SpokeIdentify.lean`](../Chiral/SpokeIdentify.lean) | 71 | Identification of the four stored residuals on the vacuum |
| [`Chiral/SpokeInverse.lean`](../Chiral/SpokeInverse.lean) | 80 | Restriction of a sector inverse to any invariant subspace of columns |
| [`Chiral/SpokeJacobi.lean`](../Chiral/SpokeJacobi.lean) | 83 | Tridiagonal coefficients in the common and transverse channels |
| [`Chiral/SpokeMass.lean`](../Chiral/SpokeMass.lean) | 53 | Bounds from the common and transverse columns, including the plane limit |
| [`Chiral/SpokeOrigin.lean`](../Chiral/SpokeOrigin.lean) | 82 | The transverse complement anticommutes with both physical tips |
| [`Chiral/SpokePacket.lean`](../Chiral/SpokePacket.lean) | 86 | A common wave packet and a transverse packet for each ray of the star |
| [`Chiral/SpokePay.lean`](../Chiral/SpokePay.lean) | 71 | The defect Hamiltonian and the Gram metric on aligned columns |
| [`Chiral/SpokePhysical.lean`](../Chiral/SpokePhysical.lean) | 83 | The physical representatives of all five integer actions |
| [`Chiral/SpokePrimary.lean`](../Chiral/SpokePrimary.lean) | 4676 | Sparse primal vectors for the common and transverse channels |
| [`Chiral/SpokeProjection.lean`](../Chiral/SpokeProjection.lean) | 80 | Projection rule for words on distinct rays in the physical vacuum |
| [`Chiral/SpokeReadTests.lean`](../Chiral/SpokeReadTests.lean) | 65 | Integer certificates as simultaneous estimates on a physical vacuum |
| [`Chiral/SpokeReadout.lean`](../Chiral/SpokeReadout.lean) | 65 | Read integer squared norms, sparse pairings and the head in a mixed vacuum |
| [`Chiral/SpokeRotate.lean`](../Chiral/SpokeRotate.lean) | 75 | Integer rotation of any trial column, tested against an exact ket |
| [`Chiral/SpokeStar.lean`](../Chiral/SpokeStar.lean) | 52 | Invariance under the exact two resolvents and the angular metric |
| [`Chiral/SpokeTangent.lean`](../Chiral/SpokeTangent.lean) | 80 | Spin center and each oriented bond vector, including the missing nodes |
| [`Chiral/SpokeTests.lean`](../Chiral/SpokeTests.lean) | 52 | Transfer of four tested columns to physical spin equations |
| [`Chiral/SpokeTips.lean`](../Chiral/SpokeTips.lean) | 77 | Approximate physical tips and their exact action on the integral columns |
| [`Chiral/SpokeVacuum.lean`](../Chiral/SpokeVacuum.lean) | 69 | Empty orthogonal channel and invariance under a family of commutators |
| [`Chiral/SpokeValid.lean`](../Chiral/SpokeValid.lean) | 68 | Preservation of index order including the two leakage slots |
| [`Chiral/SpreadGate.lean`](../Chiral/SpreadGate.lean) | 84 | Propagation of the exact cross-gap inverse generator |
| [`Chiral/SpreadMap.lean`](../Chiral/SpreadMap.lean) | 91 | Two-sided locality estimates that survive composition and limits |
| [`Chiral/Stabilizer.lean`](../Chiral/Stabilizer.lean) | 72 | The graded implementation of a stabilizer, including the far stem sign |
| [`Chiral/StarBalance.lean`](../Chiral/StarBalance.lean) | 105 | An exact discrete divergence puts the two star centres in the same cell |
| [`Chiral/StarCenter.lean`](../Chiral/StarCenter.lean) | 73 | Zero boundary for three distinct dual edges forces one spin center |
| [`Chiral/StarLocal.lean`](../Chiral/StarLocal.lean) | 91 | Uniform localization and odd time parity of the six-vertex sum |
| [`Chiral/StarMass.lean`](../Chiral/StarMass.lean) | 70 | The microscopic chiral coefficient from a local filtered interaction |
| [`Chiral/StarMatch.lean`](../Chiral/StarMatch.lean) | 48 | The local filtered interaction has the certified periodic compression |
| [`Chiral/StarMotion.lean`](../Chiral/StarMotion.lean) | 69 | Coupling dependence of the uncompressed microscopic star |
| [`Chiral/StarPinned.lean`](../Chiral/StarPinned.lean) | 91 | The two possible star centres at a fixed first field edge |
| [`Chiral/StarSystem.lean`](../Chiral/StarSystem.lean) | 100 | Local inverse equations and the positive form in the quadratic coefficient |
| [`Chiral/Stars.lean`](../Chiral/Stars.lean) | 126 | An exact sum over stars with all eight endpoint assignments |
| [`Chiral/StartCone.lean`](../Chiral/StartCone.lean) | 56 | Initial propagation estimate directly from the finite-range spin layer |
| [`Chiral/StartingBand.lean`](../Chiral/StartingBand.lean) | 56 | Initial separation without assuming a gap for the final path |
| [`Chiral/StateLimit.lean`](../Chiral/StateLimit.lean) | 88 | Retaining an actual physical eigenspace at a parameter limit |
| [`Chiral/StepBand.lean`](../Chiral/StepBand.lean) | 59 | Finite-step band transport with no choice of differentiable eigenvectors |
| [`Chiral/StepCost.lean`](../Chiral/StepCost.lean) | 72 | A volume-dependent quadratic error for one short unitary step |
| [`Chiral/Stieltjes.lean`](../Chiral/Stieltjes.lean) | 86 | A one-sided quadrature at every positive imaginary frequency |
| [`Chiral/Stitch.lean`](../Chiral/Stitch.lean) | 78 | Telescoping corrections of stabilized representatives |
| [`Chiral/StoppedDrive.lean`](../Chiral/StoppedDrive.lean) | 57 | Band estimates at all prescribed spatial times |
| [`Chiral/StreamCompact.lean`](../Chiral/StreamCompact.lean) | 67 | Simultaneous cofinal limits of bounded coefficients on a fixed patch |
| [`Chiral/StreamDisplay.lean`](../Chiral/StreamDisplay.lean) | 75 | Norm limits in the physical spin representation |
| [`Chiral/StreamDistance.lean`](../Chiral/StreamDistance.lean) | 71 | Contractivity and arbitrary inverse powers of the support radius |
| [`Chiral/StreamExpect.lean`](../Chiral/StreamExpect.lean) | 75 | Transport of the entire even word and its state |
| [`Chiral/StreamPatch.lean`](../Chiral/StreamPatch.lean) | 61 | Passing from finite cells to a common local expression on the plane |
| [`Chiral/StreamProduct.lean`](../Chiral/StreamProduct.lean) | 87 | Passing products and adjoints through the same norm approximation |
| [`Chiral/StreamSplit.lean`](../Chiral/StreamSplit.lean) | 82 | Splitting local streams by a fixed Pauli key |
| [`Chiral/StreamTail.lean`](../Chiral/StreamTail.lean) | 74 | One local representative for all powers of the transport error |
| [`Chiral/StreamUnit.lean`](../Chiral/StreamUnit.lean) | 56 | Clifford relations in operator norm |
| [`Chiral/StringCAR.lean`](../Chiral/StringCAR.lean) | 80 | Clifford relations and the local signs in the two-point function |
| [`Chiral/StringGrid.lean`](../Chiral/StringGrid.lean) | 69 | Removing the route signs and fixing the Fourier orientation |
| [`Chiral/StringModes.lean`](../Chiral/StringModes.lean) | 96 | Density of the modes measured by finite pairs of spin strings |
| [`Chiral/StringState.lean`](../Chiral/StringState.lean) | 62 | The even two-point function in every state of the band |
| [`Chiral/StringWick.lean`](../Chiral/StringWick.lean) | 59 | All finite spin-string moments in a single physical vacuum |
| [`Chiral/Subquartic.lean`](../Chiral/Subquartic.lean) | 70 | A threshold between fourth order and every smaller fixed exponent |
| [`Chiral/SubtractMean.lean`](../Chiral/SubtractMean.lean) | 69 | Subtracting a real mean before compression to the high subspace |
| [`Chiral/Swap.lean`](../Chiral/Swap.lean) | 134 | A unitary exchange between two Clifford families |
| [`Chiral/SwapPatch.lean`](../Chiral/SwapPatch.lean) | 117 | A comparison proportional to the square of the support size |
| [`Chiral/SwapSpin.lean`](../Chiral/SwapSpin.lean) | 91 | Patch comparison in the same spin sector at two couplings |
| [`Chiral/SweepFrequency.lean`](../Chiral/SweepFrequency.lean) | 78 | Exact frequency support of arbitrary nested predecessors |
| [`Chiral/SweepLeak.lean`](../Chiral/SweepLeak.lean) | 67 | Controlling the entire predecessor projection outside a larger window |
| [`Chiral/SweepResidual.lean`](../Chiral/SweepResidual.lean) | 62 | Leakage of a locally prepared high-frequency column into the undetected space |
| [`Chiral/SwitchEnergy.lean`](../Chiral/SwitchEnergy.lean) | 71 | Quarter-turn intertwining of all energy moments |
| [`Chiral/Symbol.lean`](../Chiral/Symbol.lean) | 104 | Exact two-sublattice symbol and the sign of the oriented mass |
| [`Chiral/TailPiece.lean`](../Chiral/TailPiece.lean) | 82 | Duhamel tails preserve each localized moment |
| [`Chiral/Taylor.lean`](../Chiral/Taylor.lean) | 71 | Taylor identities with their operator-valued tails |
| [`Chiral/TaylorRoot.lean`](../Chiral/TaylorRoot.lean) | 87 | Taylor coefficients and upper and lower polynomials for the square root |
| [`Chiral/Tensor.lean`](../Chiral/Tensor.lean) | 145 | Two anticommuting copies on a tensor product |
| [`Chiral/ThreeColor.lean`](../Chiral/ThreeColor.lean) | 92 | Period-three waves at both sublattices on all multiples of three |
| [`Chiral/ThreeSheets.lean`](../Chiral/ThreeSheets.lean) | 76 | Enumerating the three distinct nonperiodic spin vacua |
| [`Chiral/TimeFormula.lean`](../Chiral/TimeFormula.lean) | 60 | Exact smooth filters, uniform norm bounds |
| [`Chiral/TimeKernel.lean`](../Chiral/TimeKernel.lean) | 86 | Two norm integrals independent of the Hilbert-space dimension |
| [`Chiral/TimedAdd.lean`](../Chiral/TimedAdd.lean) | 72 | Update a propagation bound after adding an interaction layer |
| [`Chiral/TimedFilter.lean`](../Chiral/TimedFilter.lean) | 75 | The two exact frequency filters preserve a spatial moment at scale g |
| [`Chiral/TimedTransfer.lean`](../Chiral/TimedTransfer.lean) | 75 | Preservation of one spatial moment at arbitrary times |
| [`Chiral/TimedWalk.lean`](../Chiral/TimedWalk.lean) | 90 | All-time extension with polynomial growth at a smaller frequency |
| [`Chiral/ToneMotion.lean`](../Chiral/ToneMotion.lean) | 93 | Lipschitz bound on both plane waves in an expanding box |
| [`Chiral/TopCorner.lean`](../Chiral/TopCorner.lean) | 87 | Compression back to the physical spin summand |
| [`Chiral/TorusBound.lean`](../Chiral/TorusBound.lean) | 51 | A volume independent majorant valid up to and including the seam |
| [`Chiral/TorusChart.lean`](../Chiral/TorusChart.lean) | 74 | One representative per cell with the correct periodic distance |
| [`Chiral/TorusConvergence.lean`](../Chiral/TorusConvergence.lean) | 50 | Convergence of the entire spin covariance in exponentially weighted total variation |
| [`Chiral/TorusSample.lean`](../Chiral/TorusSample.lean) | 53 | Finite connected structure factors of the microscopic spin state |
| [`Chiral/TorusUniform.lean`](../Chiral/TorusUniform.lean) | 55 | Uniform convergence in momentum of microscopic connected structure factors |
| [`Chiral/Tracked.lean`](../Chiral/Tracked.lean) | 66 | Accumulation of the energy and subspace errors in the moving frame |
| [`Chiral/Transfer.lean`](../Chiral/Transfer.lean) | 137 | Hermitian transfer and the full-frequency circle bound |
| [`Chiral/TransferScale.lean`](../Chiral/TransferScale.lean) | 62 | Controlling every rotation cost by a single condition on the initial scale |
| [`Chiral/Transport.lean`](../Chiral/Transport.lean) | 189 | Matching local matrix powers on an open rectangle |
| [`Chiral/TransportedLow.lean`](../Chiral/TransportedLow.lean) | 75 | Every flat sector uses a single auxiliary vacuum, including the periodic sector |
| [`Chiral/Travel.lean`](../Chiral/Travel.lean) | 84 | Finite propagation estimates for products of approximate contractions |
| [`Chiral/TravelBand.lean`](../Chiral/TravelBand.lean) | 77 | Spatial estimates for the localized rotations and the complementary global rotations |
| [`Chiral/TravelFlow.lean`](../Chiral/TravelFlow.lean) | 80 | A product of two truncated flows compared on an interior ball |
| [`Chiral/TravelMask.lean`](../Chiral/TravelMask.lean) | 65 | Simultaneous localization of the two frequency signs |
| [`Chiral/TravelProduct.lean`](../Chiral/TravelProduct.lean) | 83 | Locality of products and spatial compressions |
| [`Chiral/TriadFourier.lean`](../Chiral/TriadFourier.lean) | 63 | Fourier formula for the oriented sum and convex combinations of the three vacua |
| [`Chiral/TriadGrid.lean`](../Chiral/TriadGrid.lean) | 64 | Parseval identity on arbitrary distinct cell displacements |
| [`Chiral/TriadModes.lean`](../Chiral/TriadModes.lean) | 96 | Six distinct Fourier modes of the three cyclic pairs |
| [`Chiral/TriadPauli.lean`](../Chiral/TriadPauli.lean) | 70 | Three nearest B legs exactly give the Pauli chirality at one A site |
| [`Chiral/TriadPhase.lean`](../Chiral/TriadPhase.lean) | 58 | Read the mass sign from the same local probe throughout the microscopic deformation |
| [`Chiral/TriadRadius.lean`](../Chiral/TriadRadius.lean) | 40 | One fixed support radius for all volumes and all band states |
| [`Chiral/TriadRead.lean`](../Chiral/TriadRead.lean) | 55 | The sign and size of local transported chirality in any state of the band |
| [`Chiral/TriadWeight.lean`](../Chiral/TriadWeight.lean) | 75 | A twist-independent lower bound for the oriented three-spin expectation |
| [`Chiral/TriadWindow.lean`](../Chiral/TriadWindow.lean) | 65 | The Pauli projection of the transported local chirality |
| [`Chiral/Triplet.lean`](../Chiral/Triplet.lean) | 76 | Three distinct spin structures in the transported band |
| [`Chiral/TunedLocal.lean`](../Chiral/TunedLocal.lean) | 93 | Local moment bounds for the tuned second and third order residuals |
| [`Chiral/TunedSilence.lean`](../Chiral/TunedSilence.lean) | 67 | Vanishing of every limiting nodal test on the tuned interactions |
| [`Chiral/Twin.lean`](../Chiral/Twin.lean) | 84 | Two limits interchanged by time reversal |
| [`Chiral/Twirl.lean`](../Chiral/Twirl.lean) | 108 | Control by one-site commutators, without dependence on the complement |
| [`Chiral/Twists.lean`](../Chiral/Twists.lean) | 134 | A physical spin rotation realizing any prescribed pair of boundary signs |
| [`Chiral/TwoFlows.lean`](../Chiral/TwoFlows.lean) | 87 | Volume independent Lipschitz propagation of localized observables |
| [`Chiral/TwoGap.lean`](../Chiral/TwoGap.lean) | 117 | Transporting a two-quantum gap without a choice of continuous eigenvectors |
| [`Chiral/TwoSources.lean`](../Chiral/TwoSources.lean) | 75 | Two exact equations for the one-edge trial vectors |
| [`Chiral/Under.lean`](../Chiral/Under.lean) | 91 | Spectral restriction with a closed upper endpoint |
| [`Chiral/UniformFilter.lean`](../Chiral/UniformFilter.lean) | 84 | A common propagation speed and local filter estimates on the whole coupling patch |
| [`Chiral/UnitLevels.lean`](../Chiral/UnitLevels.lean) | 95 | Rescaling all ordered eigenvalues and all choices of the spectral frame |
| [`Chiral/UnitStep.lean`](../Chiral/UnitStep.lean) | 88 | Single-cell movement of envelopes and slow powers |
| [`Chiral/Unwind.lean`](../Chiral/Unwind.lean) | 84 | Removing periodic link signs exactly, including both torus seams |
| [`Chiral/VacLocal.lean`](../Chiral/VacLocal.lean) | 89 | Local comparisons on the rank-one spin slices |
| [`Chiral/VacSupport.lean`](../Chiral/VacSupport.lean) | 134 | Uniqueness of the vacuum after adjoining the odd sector |
| [`Chiral/VacuumExchange.lean`](../Chiral/VacuumExchange.lean) | 69 | Projection onto the physical vacuum under exact exchange |
| [`Chiral/VacuumFibre.lean`](../Chiral/VacuumFibre.lean) | 94 | Exact scalar endpoint of a full rotation in a single flux sector |
| [`Chiral/VacuumGrid.lean`](../Chiral/VacuumGrid.lean) | 105 | Certified integer data for every radial moment through degree 123 |
| [`Chiral/VacuumWave.lean`](../Chiral/VacuumWave.lean) | 87 | The normalized trace on the massless physical vacuum and its null waves |
| [`Chiral/ValueBound.lean`](../Chiral/ValueBound.lean) | 77 | An unconditional volume-independent upper bound for the cubic response |
| [`Chiral/VectorCompletion.lean`](../Chiral/VectorCompletion.lean) | 98 | Completing the state seminorm and factoring out the null space |
| [`Chiral/VectorEstimates.lean`](../Chiral/VectorEstimates.lean) | 66 | A common radius of analyticity and the energy gap on test vectors |
| [`Chiral/VectorGram.lean`](../Chiral/VectorGram.lean) | 85 | The positive semidefinite scalar product from the periodic spin state |
| [`Chiral/VectorSymmetry.lean`](../Chiral/VectorSymmetry.lean) | 54 | Symmetry via exact finite ground eigenstates in the same periodic limit |
| [`Chiral/Walk.lean`](../Chiral/Walk.lean) | 90 | Creative telescoping for the honeycomb walk counts |
| [`Chiral/WalkAccept.lean`](../Chiral/WalkAccept.lean) | 79 | Validation of the integer enclosures at the two starting indices |
| [`Chiral/WalkAnchors.lean`](../Chiral/WalkAnchors.lean) | 101 | Walk certificate for the high odd moments and proposed downward intervals |
| [`Chiral/WalkScan.lean`](../Chiral/WalkScan.lean) | 104 | Integer evaluation of two neighboring complementary walks at each step |
| [`Chiral/WatchCost.lean`](../Chiral/WatchCost.lean) | 76 | Uniform growth coefficient for interactions with one finite spatial moment |
| [`Chiral/WatchFlow.lean`](../Chiral/WatchFlow.lean) | 79 | Local-in-time Gronwall and the derivative in a rotating frame |
| [`Chiral/WatchLayer.lean`](../Chiral/WatchLayer.lean) | 68 | Area cost for the visible part of an interaction layer |
| [`Chiral/WatchMove.lean`](../Chiral/WatchMove.lean) | 71 | Growth under arbitrary time-dependent Hamiltonians, including backwards motion |
| [`Chiral/WatchTail.lean`](../Chiral/WatchTail.lean) | 70 | Polynomial tails measured from the starting radius |
| [`Chiral/Wave.lean`](../Chiral/Wave.lean) | 77 | Schwartz-time representation of the exact frequency cutoff |
| [`Chiral/WaveResponse.lean`](../Chiral/WaveResponse.lean) | 63 | Unnormalized quadratic responses at the four nodal waves |
| [`Chiral/WholeCAR.lean`](../Chiral/WholeCAR.lean) | 43 | The common periodic spin state contains the exact integer-labelled string algebra |
| [`Chiral/WholeClifford.lean`](../Chiral/WholeClifford.lean) | 62 | Exact signed Clifford legs on every sufficiently large torus |
| [`Chiral/WholeCliffordState.lean`](../Chiral/WholeCliffordState.lean) | 53 | The quasi-free state of the full Clifford family |
| [`Chiral/WholeDouble.lean`](../Chiral/WholeDouble.lean) | 61 | Self-adjoint Majoranas on the Hilbert direct sum of two spin sectors |
| [`Chiral/WholeEndpoint.lean`](../Chiral/WholeEndpoint.lean) | 74 | A cofinal family of transported tori with endpoint band states |
| [`Chiral/WholeGrid.lean`](../Chiral/WholeGrid.lean) | 46 | Integer-label contractions are exactly twisted momentum averages |
| [`Chiral/WholeLift.lean`](../Chiral/WholeLift.lean) | 67 | All signed legs in the same physical representation |
| [`Chiral/WholeLimit.lean`](../Chiral/WholeLimit.lean) | 68 | Common Wick limits for all signed labels and all twists |
| [`Chiral/WholeLoops.lean`](../Chiral/WholeLoops.lean) | 87 | Axial circuits remove artificial long routes on a torus |
| [`Chiral/WholeMixture.lean`](../Chiral/WholeMixture.lean) | 63 | Reduction to three signed Gaussian sheets for arbitrary band states |
| [`Chiral/WholePowers.lean`](../Chiral/WholePowers.lean) | 59 | Cancellation between a winding sign and a negative Fourier exponent |
| [`Chiral/WholeRelabel.lean`](../Chiral/WholeRelabel.lean) | 66 | Wick polynomials under reduction of integer labels modulo the torus |
| [`Chiral/WholeShort.lean`](../Chiral/WholeShort.lean) | 87 | Shortening the circuit to the fixed signed coordinate |
| [`Chiral/WholeState.lean`](../Chiral/WholeState.lean) | 42 | Limit of arbitrary transported moments on a common cofinal sequence |
| [`Chiral/WholeSupport.lean`](../Chiral/WholeSupport.lean) | 113 | Support of each signed leg within its Manhattan length |
| [`Chiral/WholeTori.lean`](../Chiral/WholeTori.lean) | 57 | Joint finite-volume approximation of the plane operators |
| [`Chiral/WholeVacuum.lean`](../Chiral/WholeVacuum.lean) | 66 | All signed physical words in one vacuum |
| [`Chiral/WholeWick.lean`](../Chiral/WholeWick.lean) | 61 | All physical moments on the whole integer lattice along the gapped path |
| [`Chiral/WholeWickSigns.lean`](../Chiral/WholeWickSigns.lean) | 34 | A sign on each letter in every Wick contraction |
| [`Chiral/WholeWind.lean`](../Chiral/WholeWind.lean) | 66 | Values of the correcting circuits in any flat gauge |
| [`Chiral/WholeWord.lean`](../Chiral/WholeWord.lean) | 82 | Exact action of all circuit corrections on every flat vacuum |
| [`Chiral/WickBand.lean`](../Chiral/WickBand.lean) | 66 | Exact finite mixtures of the three Gaussian vacua for all string words |
| [`Chiral/WickInverse.lean`](../Chiral/WickInverse.lean) | 87 | Differentiating the true inverse in one flux block |
| [`Chiral/WickLimit.lean`](../Chiral/WickLimit.lean) | 66 | Uniform thermodynamic limit of every Wick polynomial |
| [`Chiral/WickMetric.lean`](../Chiral/WickMetric.lean) | 68 | The two equivalent expressions for a mixed vacuum coefficient |
| [`Chiral/WickPair.lean`](../Chiral/WickPair.lean) | 103 | Two graded Clifford derivatives on even observables |
| [`Chiral/WickPath.lean`](../Chiral/WickPath.lean) | 79 | One oriented cubic path and its two-Majorana coefficient |
| [`Chiral/WickRatio.lean`](../Chiral/WickRatio.lean) | 75 | Ratio of six third-order paths to the three explicit chiral couplings |
| [`Chiral/WickWaves.lean`](../Chiral/WickWaves.lean) | 90 | Real external coordinates on the three neighbors of a star |
| [`Chiral/Winding.lean`](../Chiral/Winding.lean) | 120 | All four boundary conditions occur once in the dimer code |
| [`Chiral/Window.lean`](../Chiral/Window.lean) | 133 | The three-dimensional vacuum projector in the full spin Hilbert space |
| [`Chiral/WindowCompare.lean`](../Chiral/WindowCompare.lean) | 61 | Functional calculus on a window with no assumptions on distant rows |
| [`Chiral/WindowEnergy.lean`](../Chiral/WindowEnergy.lean) | 57 | Arbitrarily high moments after the soft rotation and exchange |
| [`Chiral/WindowSetup.lean`](../Chiral/WindowSetup.lean) | 64 | Scalar choices for the relative form estimate |
| [`Chiral/WordBlocks.lean`](../Chiral/WordBlocks.lean) | 67 | Physical blocks of arbitrary Majorana words and sector selection |
