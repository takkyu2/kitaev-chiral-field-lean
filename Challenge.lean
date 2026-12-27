module

public import Mathlib

/-!
# Theorem I for the spin-1/2 honeycomb model

The full statement is `Kitaev.Claim.TheoremI`.

Each cell has sites A and B. Axes 0, 1, 2 mean x, y, z. Pauli eigenvalues are ±1.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

section SpinModel

abbrev Axis := Fin 3
abbrev Triple := Axis → ℝ
abbrev Cell (L : ℕ) := ZMod L × ZMod L
abbrev Site (L : ℕ) := Cell L × Bool
abbrev Spin (ι : Type) := ι → Bool
abbrev Op (d : Type) := Matrix d d ℂ
abbrev Space (L : ℕ) := Spin (Site L)

/-- A is false. Its neighbours are B(r+e₁), B(r+e₂), B(r). -/
def bond (L : ℕ) (r : Cell L) (a : Axis) : Site L × Site L :=
  ((r, false), (r + ![(1,0), (0,1), (0,0)] a, true))

def ringDist {L : ℕ} (s t : ZMod L) := min (s - t).val (t - s).val
def separation {L : ℕ} (i j : Site L) :=
  max (ringDist i.1.1 j.1.1) (ringDist i.1.2 j.1.2)

variable {ι : Type} [DecidableEq ι]

def turn (i : ι) (a : Axis) (s : Spin ι) : Spin ι :=
  if a = 2 then s else Function.update s i (!s i)
/-- false is spin up. In particular Y|↑⟩ = i|↓⟩. -/
def phase (a : Axis) (b : Bool) : ℂ :=
  ![1, if b then -Complex.I else Complex.I, if b then -1 else 1] a
def σ [Fintype ι] (i : ι) (a : Axis) : Op (Spin ι) :=
  Matrix.of fun t s => if t = turn i a s then phase a (s i) else 0

def pair [Fintype ι] (e : ι × ι) (a : Axis) : Op (Spin ι) :=
  σ e.1 a * σ e.2 a

def H (K : Triple) (J : ℝ) (h : Triple) (L : ℕ) [NeZero L] : Op (Space L) :=
  -(∑ r : Cell L, ∑ a, (K a : ℂ) • pair (bond L r a) a)
  + (J : ℂ) • (∑ r : Cell L, ∑ a, ∑ b, pair (bond L r a) b)
  - (∑ i : Site L, ∑ a, (h a : ℂ) • σ i a)

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Increasing order with multiplicity. -/
def levels (A : Op d) : List ℝ := ((A.charpoly.roots.map Complex.re).sort (· ≥ ·)).reverse
def E (A : Op d) (k : ℕ) := (levels A)[k - 1]?.getD 0

abbrev Frame (d : Type) [Fintype d] :=
  OrthonormalBasis (Fin (Fintype.card d)) ℂ (EuclideanSpace ℂ d)
def Diagonalizes (A : Op d) (B : Frame d) : Prop :=
  ∀ i, A *ᵥ (B i).ofLp = (E A (i.val + 1) : ℂ) • (B i).ofLp
def pure (v : EuclideanSpace ℂ d) : Op d := vecMulVec v.ofLp (star v.ofLp)

/-- Projection on the first three eigenvectors. -/
def band (B : Frame d) : Op d := ∑ i, if i.val < 3 then pure (B i) else 0

def State (R : Op d) : Prop := R.PosSemidef ∧ R.trace = 1
def InBand (B : Frame d) (R : Op d) : Prop := State R ∧ band B * R = R
def mean (R A : Op d) : ℂ := (R * A).trace
def connected [Fintype ι] (R : Op (Spin ι)) (i j : ι) (a b : Axis) : ℂ :=
  mean R (σ i a * σ j b) - mean R (σ i a) * mean R (σ j b)

/-- Commutes with every spin outside the cell ball. -/
def Local {L : ℕ} [NeZero L] (i : Site L) (r : ℕ) (O : Op (Space L)) : Prop :=
  ∀ j, r < separation i j → ∀ a, Commute O (σ j a)

def offset (L : ℕ) (a : Axis) : Cell L := ![(1,0), (0,1), (0,0)] a

def nbr {L : ℕ} (i : Site L) (a : Axis) : Site L :=
  if i.2 then (i.1 - offset L a, false) else (i.1 + offset L a, true)

def tripleSpin {L : ℕ} [NeZero L] (i : Site L) (a : Axis) : Op (Space L) :=
  σ (nbr i a) a * σ i (a + 2) * σ (nbr i (a+1)) (a+1)

def chirality (L : ℕ) [NeZero L] : Op (Space L) :=
  ∑ i : Site L, ∑ a : Axis, tripleSpin i a

/-- Six three-spin terms per cell. -/
def spinH (K : Triple) (J : ℝ) (h : Triple) (κ : ℝ) (L : ℕ) [NeZero L] : Op (Space L) :=
  H K J h L - (κ : ℂ) • chirality L

end SpinModel

open Filter Topology
open scoped MatrixOrder
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L]
variable {α n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## Short spin paths and their odd Clifford legs -/

abbrev Obs (L : ℕ) := Op (Space L)
def sa (r : Cell L) (a : Axis) : Obs L := σ (r,false) a
def sb (r : Cell L) (a : Axis) : Obs L := σ (r,true) a
def az (r : Cell L) := sa r 2 * sb r 2
def ex {L : ℕ} : Cell L := (1, 0)
def ey {L : ℕ} : Cell L := (0, 1)

def word (l : List α) (f : α → Op d) : Op d := (l.map f).prod
def dress (U A : Op d) := U * A * star U

namespace Paths
def step {L : ℕ} (a : Bool) : Cell L := if a then ey else ex
def axis (a : Bool) : Axis := if a then 1 else 0
def edge (r : Cell L) (a : Bool) : Obs L := sa r (axis a) * sb (r+step a) (axis a)
def link (r : Cell L) (a : Bool) : Obs L := edge r a * az (r+step a)
def lineCell (L : ℕ) (b : Bool) (t : ℕ) : Cell L :=
  if b then (0,(t:ZMod L)) else ((t:ZMod L),0)
def around (q : Cell L) (a : Bool) (n : ℕ) :=
  word (List.range n) fun t => link (q + lineCell L a t) a
abbrev Pin (L : ℕ) := Cell L ⊕ Cell L
def exchange (x y : ℝ) : Triple := ![x,y,1]
def exactH (L : ℕ) [NeZero L] (x y κ : ℝ) := spinH (exchange x y) 0 0 κ L
def rad (p q : Cell L) := max (ringDist p.1 q.1) (ringDist p.2 q.2)
end Paths

namespace Majorana

/-- Two odd legs give a physical product. -/
structure Legs (U : n → Op d) : Prop where
  unit : ∀ i, U i ∈ unitary (Op d)
  skew : ∀ i j, i ≠ j → star (U i) * U j = -(star (U j) * U i)
end Majorana

namespace Swap
def gamma (U : n → Op d) (i : n) : Op (d ⊕ d) := fromBlocks 0 (star (U i)) (U i) 0
end Swap

namespace Propagation
def center (K : Triple) (J : ℝ) (h : Triple) (κ : ℝ) (p : Cell L) : Obs L :=
  -(∑ a, (K a:ℂ) • pair (bond L p a) a)
  + (J:ℂ) • (∑ a, ∑ b, pair (bond L p a) b)
  - (∑ b, ∑ a, (h a:ℂ) • σ (p,b) a)
  - (κ:ℂ) • (∑ b, ∑ a, tripleSpin (p,b) a)
end Propagation

namespace Thermal
open Paths
def Slow (f : Cell L → ℝ) :=
  (∀ p, f p ∈ Set.Icc (0:ℝ) 1) ∧
  ∀ p q, L * |f p - f q| ≤ 64 * rad p q
end Thermal

/-! ## The occupied line and its oriented degree -/

namespace Bloch
open Real

def Near (x : ℝ) := 4/5 ≤ x ∧ x ≤ 6/5
def f (x y : ℝ) (z w : ℂ) := (1 : ℂ) + x*z + y*w

/-- Orientation ordered by the A-to-B primitive translations. -/
def S (z w : ℂ) := z.im - w.im + (w * star z).im
def center (x y : ℝ) := (y^2-x^2-1)/(2*x)
def height (x y : ℝ) := √(1-center x y ^ 2)
def weight (x y : ℝ) := (x+y+1)/y
def strength (x y : ℝ) := weight x y * height x y

/-- Half-energy, in units of the z exchange. -/
def deltaSq (x y κ : ℝ) (z w : ℂ) := ‖f x y z w‖^2 + (2*κ*S z w)^2
def delta (x y κ : ℝ) (z w : ℂ) := √(deltaSq x y κ z w)
def symbol (x y κ : ℝ) (z w : ℂ) : Op (Fin 2) :=
  !![↑(2*κ*S z w : ℝ), Complex.I * f x y z w;
    star (Complex.I * f x y z w), -↑(2*κ*S z w : ℝ)]

def occupied (x y κ : ℝ) (z w : ℂ) : Op (Fin 2) :=
  ((2:ℂ)⁻¹) • (1 - (delta x y κ z w : ℂ)⁻¹ • symbol x y κ z w)
def north : Op (Fin 2) := !![1,0;0,0]
def turnPhase (z : ℂ) (t : ℝ) : ℂ := z * Complex.exp (↑t * Complex.I)
def coord (P : ℂ → ℂ → Op (Fin 2)) (z w : ℂ) := P z w 1 0
def tangent₁ (P : ℂ → ℂ → Op (Fin 2)) (z w : ℂ) :=
  deriv (fun t => coord P (turnPhase z t) w) 0
def tangent₂ (P : ℂ → ℂ → Op (Fin 2)) (z w : ℂ) :=
  deriv (fun t => coord P z (turnPhase w t)) 0

/-- Lower-left chart at north. -/
def jacobian (P : ℂ → ℂ → Op (Fin 2)) (z w : ℂ) :=
  (tangent₁ P z w).re * (tangent₂ P z w).im -
    (tangent₁ P z w).im * (tangent₂ P z w).re
def torus := {p : ℂ × ℂ | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1}

def northSet (P : ℂ → ℂ → Op (Fin 2)) :=
  {p : ℂ × ℂ | p ∈ torus ∧ P p.1 p.2 = north}

/-- Degree for a smooth line with a finite regular north fibre. -/
def chern (P : ℂ → ℂ → Op (Fin 2)) : ℤ :=
  (({p ∈ northSet P | 0 < jacobian P p.1 p.2}.ncard) : ℤ) -
    (({p ∈ northSet P | jacobian P p.1 p.2 < 0}.ncard) : ℤ)

def circlePoint (t : ℝ) := Complex.exp (↑t * Complex.I)
def angles (V : ℂ → ℂ → Op (Fin 2)) (p : ℝ × ℝ) :=
  V (circlePoint p.1) (circlePoint p.2)
def angleDeriv (V : ℂ → ℂ → Op (Fin 2)) (v p : ℝ × ℝ) : Op (Fin 2) :=
  Matrix.of fun i j => fderiv ℝ (fun q => angles V q i j) p v
def curvature (V : ℂ → ℂ → Op (Fin 2)) (p : ℝ × ℝ) :=
  let X := angleDeriv V (1,0) p
  let Y := angleDeriv V (0,1) p
  (Matrix.trace (angles V p * (X*Y - Y*X))).im

/-- (2πi)⁻¹ times the integrated trace of P [∂₁P, ∂₂P], in the same angular order. -/
def berry (V : ℂ → ℂ → Op (Fin 2)) : ℝ :=
  (∫ p in Set.Ioc (-π) π ×ˢ Set.Ioc (-π) π, curvature V p
    ∂(MeasureTheory.volume.prod MeasureTheory.volume)) / (2*π)
end Bloch

namespace FluxBound
def twice (Y : Op ι) := fromBlocks Y 0 0 Y
end FluxBound

namespace Matter
open FluxBound
def fibres (A : ι → Op (Fin 2)) : Op (ι ⊕ ι) :=
  fromBlocks (diagonal (fun i => A i 0 0)) (diagonal (fun i => A i 0 1))
    (diagonal (fun i => A i 1 0)) (diagonal (fun i => A i 1 1))
def bundle (U : Op ι) (F : ι → Op (Fin 2)) := dress (twice U) (fibres F)
end Matter

namespace Grid
open ZMod
abbrev root (i : ZMod L) := stdAddChar i
end Grid

namespace QuasiFree
def contract (M : ι → ι → ℂ) (E : List ι → ℂ) (i : ι) (p : List ι) : List ι → ℂ
  | [] => 0
  | j::l => M i j * E (p++l) - contract M E i (p++[j]) l
def expansion (M : ι → ι → ℂ) : ℕ → List ι → ℂ
  | 0, [] => 1
  | 0, _::_ => 0
  | _+1, [] => 1
  | n+1, i::l => contract M (expansion M n) i [] l
def wick (M : ι → ι → ℂ) (l : List ι) := expansion M l.length l
end QuasiFree

/-! ## Covariance of the actual spin strings and its plane Fourier transform -/

namespace Effective
open Majorana Swap Paths Matter Bloch MeasureTheory QuasiFree
open scoped ContDiff
def wire (p : Cell L) : Obs L :=
  around 0 false p.1.val * around (p.1,0) true p.2.val
def stringLeg : Pin L → Obs L :=
  Sum.elim wire fun r => Complex.I • (wire r * az r)
abbrev Symbol := ℂ → ℂ → Op (Fin 2)
def samples (L : ℕ) [NeZero L] (t : Bool → ℂ) (V : Symbol) (k : Cell L) :=
  V (t false * Grid.root k.1) (t true * Grid.root k.2)
def carried (U : Obs L) (i : Pin L) := dress U (stringLeg i)

def covariance (U R : Obs L) : Op (Pin L) := Matrix.of fun i j =>
  (2:ℂ)⁻¹ * mean R (star (carried U j) * carried U i)
def waveBasis (L : ℕ) [NeZero L] (t : Bool → ℂ) : Op (Cell L) :=
  Matrix.of fun p k =>
    ((t false * Grid.root k.1)^p.1.val * (t true * Grid.root k.2)^p.2.val) / L

/-- Three pure states with distinct nonperiodic twists. -/
def triplet (U : Obs L) (F : Frame (Space L)) (V : Symbol) : Prop :=
  ∃ (R : Fin 3 → Obs L) (t : Fin 3 → Bool → ℂ),
    (∑ a, R a) = band F ∧ Function.Injective (fun a b => t a b ^ L) ∧
    (∀ a, IsStarProjection (R a) ∧ (R a).rank = 1 ∧ InBand F (R a) ∧
      (∀ b, ‖t a b‖ = 1 ∧ (t a b ^ L = 1 ∨ t a b ^ L = -1)) ∧
      ¬ (t a false ^ L = 1 ∧ t a true ^ L = 1) ∧
      covariance U (R a) = bundle (waveBasis L (t a)) (samples L (t a) V)) ∧
    ∀ a b, a ≠ b → R a * R b = 0 ∧ ∀ i j,
      R a * (star (carried U j) * carried U i) * R b = 0
abbrev Momentum := Circle × Circle
def fullTorus : TopologicalSpace.PositiveCompacts Momentum :=
  ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
def area : Measure Momentum := Measure.haarMeasure fullTorus
def corner (L : ℕ) (u : ℕ × ℕ) : Cell L := (u.1,u.2)
def side (a : Fin 2) (p : Cell L) : Pin L := if a = 0 then .inl p else .inr p
def endpoint (L : ℕ) (u : ℕ × ℕ) (a : Fin 2) := side a (corner L u)
def mode (u : ℕ × ℕ) (z : Momentum) : ℂ := (z.1:ℂ)^u.1 * (z.2:ℂ)^u.2
def kernel (V : Symbol) (u v : ℕ × ℕ) (a b : Fin 2) (z : Momentum) :=
  mode u z * V z.1 z.2 a b * star (mode v z)
def coefficient (V : Symbol) (u v : ℕ × ℕ) (a b : Fin 2) :=
  ∫ z, kernel V u v a b z ∂area
def RegularSymbol (V : Symbol) : Prop :=
  ∀ a b, Continuous (fun z : Momentum => V z.1 z.2 a b)
def SameCoefficients (W V : Symbol) : Prop :=
  ∀ u v a b, coefficient W u v a b = coefficient V u v a b

/-- All three cyclic terms at A(0), uniformly in transported band states. -/
def chiralityTest (V : Symbol) (m : ℝ) : Prop :=
  ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ (U : Obs L) F R, U ∈ unitary (Obs L) →
    triplet U F V → InBand F R →
      3*m^2/(4+6*|m|) ≤ m*(mean R (dress U (∑ a, tripleSpin ((0 : Cell L),false) a))).re

def line (x y m σ : ℝ) : Prop :=
  let V := occupied x y m
  RegularSymbol V ∧
  (∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 →
    0 < delta x y m z w ∧ IsStarProjection (V z w) ∧ (V z w).rank = 1 ∧
    symbol x y m z w * V z w = -(delta x y m z w : ℂ) • V z w ∧
    ∀ a b, ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => V p.1 p.2 a b) (z,w)) ∧
  (∃ p : ℂ × ℂ, northSet V = {p} ∧ 0 < σ * jacobian V p.1 p.2) ∧
  chern V = (if 0 < σ then 1 else -1) ∧
  Continuous (curvature V) ∧ berry V = (chern V : ℝ) ∧
  chiralityTest V m ∧
  ∀ W : Symbol, RegularSymbol W → SameCoefficients W V →
    (∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → W z w = V z w) ∧
    chern W = chern V ∧ berry W = berry V
abbrev Spot := (ℕ × ℕ) × Fin 2
def locate (L : ℕ) (i : Spot) : Pin L := endpoint L i.1 i.2
def productOp (U : Obs L) (l : List Spot) :=
  word l (gamma (carried U) ∘ locate L)
def planePairs (V : Symbol) (i j : Spot) :=
  2 * coefficient V j.1 i.1 j.2 i.2
def physicalWord (U : Obs L) (l : List Spot) : Obs L :=
  (productOp U l).toBlocks₁₁
end Effective

/-! ## Continuous band transport with two-sided locality at every scale -/

namespace Continuation

def LocalMap (U : Obs L) (C : ℕ → ℝ) : Prop :=
  ∀ (i : Site L) (s k n : ℕ) (X : Obs L), Local i s X →
    ∃ Y, Local i (s+k) Y ∧ ‖Y‖ ≤ ‖X‖ ∧
      ‖dress U X-Y‖ * ((k:ℝ)+1)^n ≤ C n*((s:ℝ)+1)^4*‖X‖
def Follows (M A : unitInterval → Obs L) (C : ℕ → ℝ) : Prop :=
  Continuous A ∧ A 0 = 1 ∧
  (∀ i, A i ∈ unitary (Obs L) ∧ LocalMap (A i) C ∧ LocalMap (star (A i)) C) ∧
  (∀ i j, LocalMap (A j * star (A i)) C) ∧
  ∀ i D F, Diagonalizes (M 0) D → Diagonalizes (M i) F →
    band F = dress (A i) (band D)
end Continuation

namespace Coupled
def normalize (t : ℝ) (h : Triple) : Triple := fun a => h a / t
def product (h : Triple) := h 0 * h 1 * h 2
end Coupled

namespace WeakSpin
open Majorana Bloch Paths Effective Thermal Continuation
def ratio (K : Triple) (i : Axis) := K i / K 2
def nodeFactor (K : Triple) := Bloch.strength (ratio K 0) (ratio K 1)
def energyUnit (K : Triple) := max (max (K 0) (K 1)) (K 2)
def magSize (h : Triple) := |h 0| + |h 1| + |h 2|
structure Input where
  K : Triple
  J : ℝ
  h : Triple
  κ : ℝ

namespace Input
variable (Q : Input)
def energy := energyUnit Q.K
def axes := Coupled.normalize Q.energy Q.K
def field := Coupled.normalize Q.energy Q.h
def q := max ((|Q.J|+magSize Q.h)/Q.energy) ((|Q.κ|/Q.energy)^((1:ℝ)/3))
def unit := Q.K 2-Q.J
def H (L : ℕ) [NeZero L] := spinH Q.K Q.J Q.h Q.κ L
end Input

def Input.amp (Q : Input) := magSize Q.h / Q.energy

/-- Coupling-dependent constants and a fixed fraction of the torus. -/
def SpinBand (A : Obs L) (u a F : ℝ) : Prop :=
  A.IsHermitian ∧ 4 ≤ Fintype.card (Space L) ∧
  E A 3 - E A 1 ≤ F*u*(L:ℝ)^2*Real.exp (-(a*L)) ∧
  (∃ D, Diagonalizes A D) ∧ ∀ D, Diagonalizes A D →
    IsStarProjection (band D) ∧ (band D).rank = 3 ∧
    (∃ R, InBand D R) ∧
    (∀ i X, Local i (L/32) X →
      ∃ z : ℂ, ‖band D * X * band D - z • band D‖ ≤ (F*Real.exp (-(a*L)))*‖X‖) ∧
    ∀ R, InBand D R → ∀ i j b e,
      ‖connected R i j b e‖ ≤ F * Real.exp (-(a*separation i j))
def Separated (A : Obs L) (M e : ℝ) : Prop :=
  M/2 ≤ E A 4-E A 3 ∧ |(E A 4-E A 3)/M-1| ≤ e
def rampCell (Q : Input) (x y m : ℝ) (B : Triple) (p : Cell L) (t : ℝ) : Obs L :=
  let R := Q.unit • Propagation.center ![x,y,1] 0 0 m p
  let V := Propagation.center (fun _ => Q.J) Q.J Q.h 0 p
  let W := Q.unit • Propagation.center B 0 0 0 p
  let H := Propagation.center Q.K Q.J Q.h Q.κ p
  R+t • (V+t • (W+t • (H+ -(R+(V+W)))))
def rampH (Q : Input) (x y m : ℝ) (B : Triple) (s : Cell L → ℝ) :=
  ∑ p, rampCell Q x y m B p (s p)
def homotopy (Q : Input) (x y m : ℝ) (B : Triple) (L : ℕ) [NeZero L] (i : unitInterval) :=
  rampH Q x y m B (fun _ : Cell L => (i:ℝ))
def Sheets (V : Effective.Symbol) (M : unitInterval → Obs L) : Prop :=
  (∀ j, (M j).IsHermitian ∧ ∃ G, Diagonalizes (M j) G) ∧
  ∀ A d, Follows M A d → ∀ j, Legs (carried (A j)) ∧
    ∀ G, Diagonalizes (M j) G → triplet (A j) G V
def BulkLimit (Q : Input) (x y m : ℝ) (B : Triple) : Prop :=
  ∀ (u v : ℕ × ℕ) (a b : Fin 2) (ε : ℝ), 0 < ε →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L → ∀ A d,
      Follows (homotopy Q x y m B L) A d → ∀ j G R,
      Diagonalizes (homotopy Q x y m B L j) G → InBand G R →
      ‖covariance (A j) R (endpoint L u a) (endpoint L v b) -
        coefficient (occupied x y m) u v a b‖ ≤ ε

def WickLimit (Q : Input) (x y m : ℝ) (B : Triple) : Prop :=
  ∀ (l : List Spot) (ε : ℝ), 0 < ε →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L → ∀ A d,
      Follows (homotopy Q x y m B L) A d → ∀ j G R,
      Diagonalizes (homotopy Q x y m B L j) G → InBand G R →
      ‖mean R (physicalWord (A j) l) - QuasiFree.wick (planePairs (occupied x y m)) l‖ ≤ ε
end WeakSpin

/-! ## Finite local spin expressions and the periodic limit -/

namespace PlaneSpin
abbrev Tile := ℤ × ℤ
abbrev Strip := Tile × Bool
abbrev Letter := Strip × Axis
def shift (a : Axis) : Tile := ![(1,0),(0,1),(0,0)] a
def size (r : Tile) := max r.1.natAbs r.2.natAbs
def box (r : ℕ) : Finset Tile :=
  Finset.Icc (-(r:ℤ)) r ×ˢ Finset.Icc (-(r:ℤ)) r
structure View where
  side : ℕ
  [nz : NeZero side]
  center : Cell side
  flip : Bool

attribute [instance] View.nz
namespace View
variable (t : View)
def point (r : Tile) : Cell t.side :=
  if t.flip then t.center - ((r.1:ZMod t.side),(r.2:ZMod t.side)) else t.center + ((r.1:ZMod t.side),(r.2:ZMod t.side))
def site (i : Strip) : Site t.side := (t.point i.1, xor t.flip i.2)
def atom (j : Letter) := σ (t.site j.1) j.2
end View
end PlaneSpin

namespace SpinLimit
open WeakSpin PlaneSpin
inductive Expr where
  | atom : Letter → Expr
  | one : Expr
  | scale : ℂ → Expr → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | adj : Expr → Expr

namespace Expr
def eval (t : View) : Expr → Obs t.side
  | atom i => t.atom i
  | one => 1
  | scale z X => z • X.eval t
  | add X Y => X.eval t + Y.eval t
  | mul X Y => X.eval t * Y.eval t
  | adj X => star (X.eval t)
def zero := scale 0 one
def sub (X Y : Expr) := add X (scale (-1) Y)
def comm (X Y : Expr) := sub (mul X Y) (mul Y X)
def many {ι : Type} (s : Finset ι) (X : ι → Expr) :=
  (s.toList.map X).foldr add zero
def span : Expr → ℕ
  | atom i => PlaneSpin.size i.1.1
  | one => 0
  | scale _ X | adj X => X.span
  | add X Y | mul X Y => max X.span Y.span
def next (i : Strip) (a : Axis) : Strip :=
  if i.2 then (i.1-PlaneSpin.shift a,false) else (i.1+PlaneSpin.shift a,true)
def bondPair (p : Tile) (a b : Axis) :=
  mul (atom ((p,false),b)) (atom (next (p,false) a,b))
def three (i : Strip) (a : Axis) :=
  mul (mul (atom (next i a,a)) (atom (i,a+2))) (atom (next i (a+1),a+1))
def cell (K : Triple) (J : ℝ) (h : Triple) (κ : ℝ) (p : Tile) : Expr :=
  let T := many Finset.univ fun a => scale (K a) (bondPair p a a)
  let U := many Finset.univ fun a => many Finset.univ fun b => bondPair p a b
  let V := many Finset.univ fun b => many Finset.univ fun a => scale (h a) (atom ((p,b),a))
  let W := many Finset.univ fun b => many Finset.univ fun a => three (p,b) a
  sub (sub (add (scale (-1) T) (scale J U)) V) (scale κ W)
end Expr

def cellTerm (Q : Input) (p : Tile) : Expr := Expr.cell Q.K Q.J Q.h Q.κ p
def derivation (Q : Input) (X : Expr) : Expr :=
  (Expr.many (box (X.span+1)) (cellTerm Q)).comm X
structure Reading (Q : Input) where
  t : View
  front : t.flip = false
  big : 2 ≤ t.side
  even : Even t.side
  F : Frame (Space t.side)
  R : Obs t.side
  diag : Diagonalizes (Q.H t.side) F
  state : InBand F R
def readings (Q : Input) : Filter (Reading Q) :=
  comap (fun w : Reading Q => w.t.side) atTop
variable {Q : Input}
def meas (X : Expr) (w : Reading Q) := mean w.R (X.eval w.t)
end SpinLimit

namespace SpectralGap
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
def margin (a : ℝ) (z : ℂ) := min ‖z‖ (a-z.re)

/-- Two-sided inverse with norm control. -/
def Inverse (G : Submodule ℂ (E × E)) (a : ℝ) (z : ℂ) :=
  ∃ B : E →L[ℂ] E, ‖B‖ ≤ (margin a z)⁻¹ ∧
    (∀ w, (B w, w + z • B w) ∈ G) ∧ ∀ u v, (u,v) ∈ G → B (v - z • u) = u
end SpectralGap

/-! ## Effective Majoranas in the cyclic spin representation -/

namespace BulkCAR
open Paths Effective MeasureTheory WeakSpin Continuation SpinLimit Bloch

abbrev Label := PlaneSpin.Tile × Fin 2

def site (L : ℕ) (i : Label) :=
  Effective.side i.2 (((i.1.1:ℤ):ZMod L),((i.1.2:ℤ):ZMod L))

def lap {L : ℕ} [NeZero L] (p : Cell L) (a : Bool) (n : ℤ) :=
  if n < 0 then around p a L else 1

def loops (L : ℕ) [NeZero L] (i : Label) : Obs L :=
  lap 0 false i.1.1 * lap (((i.1.1:ℤ):ZMod L),0) true i.1.2

/-- Unwind negative coordinates by full circuits. -/
def leg (L : ℕ) [NeZero L] (i : Label) := loops L i * stringLeg (site L i)

def mode (u : PlaneSpin.Tile) (t : Momentum) := (t.1 : ℂ)^u.1 * (t.2 : ℂ)^u.2
def kernel (V : Symbol) (i j : Label) (t : Momentum) :=
  mode j.1 t * V t.1 t.2 j.2 i.2 * star (mode i.1 t)
def pairing (V : Symbol) (i j : Label) := 2 * ∫ t, kernel V i j t ∂area

def evenWord {E : Type} [Monoid E] [Zero E] [Star E] (D : Label → E) : List Label → E
  | [] => 1
  | [_] => 0
  | i::j::l => star (D i) * D j * evenWord D l

def extent (i : Label) := i.1.1.natAbs + i.1.2.natAbs

def observed (U : Obs L) (l : List Label) :=
  evenWord (fun i => dress U (leg L i)) l

def FullWick (Q : Input) (x y m : ℝ) (B : Triple) : Prop :=
  ∀ (l : List Label) (ε : ℝ), 0 < ε →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L → ∀ A d,
      Follows (homotopy Q x y m B L) A d → ∀ j G R,
      Diagonalizes (homotopy Q x y m B L j) G → InBand G R →
      ‖mean R (observed (A j) l) - QuasiFree.wick (pairing (occupied x y m)) l‖ ≤ ε

def CyclicSpin (Q : Input) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (π : Expr → E →L[ℂ] E) (Ω : E) : Prop :=
  ‖Ω‖ = 1 ∧ DenseRange (fun X => π X Ω) ∧
  (∀ X, Tendsto (meas X) (readings Q) (𝓝 (inner ℂ Ω (π X Ω)))) ∧
  (∀ X Y : Expr, (∀ᶠ w in readings Q, X.eval w.t = Y.eval w.t) → π X = π Y) ∧
  π .one = 1 ∧ (∀ X Y : Expr, π (X.mul Y) = π X * π Y) ∧
  (∀ X Y : Expr, π (X.add Y) = π X + π Y) ∧ (∀ (z : ℂ) (X : Expr), π (X.scale z) = z • π X) ∧
  (∀ X : Expr, π X.adj = ContinuousLinearMap.adjoint (π X))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

abbrev Double (E : Type) := WithLp 2 (E × E)
def embed (v : E) : Double E := WithLp.toLp 2 (v,0)
def majorana (D : Label → E →L[ℂ] E) (i : Label) : Double E →L[ℂ] Double E :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E E).symm.toContinuousLinearMap.comp
    (((star (D i)).comp (WithLp.sndL 2 ℂ E E)).prod ((D i).comp (WithLp.fstL 2 ℂ E E)))

def Clifford (D : Label → E →L[ℂ] E) (Ω : E) (V : Effective.Symbol) : Prop :=
  let G := majorana D
  (∀ i, IsSelfAdjoint (G i) ∧ G i * G i = 1) ∧
  (∀ i j, i ≠ j → G i * G j = -(G j * G i)) ∧
  ∀ l : List Label, inner ℂ (embed Ω) ((l.map G).prod (embed Ω)) =
    QuasiFree.wick (pairing V) l

def LocalLegs (π : Expr → E →L[ℂ] E) (D : Label → E →L[ℂ] E) (d : ℕ → ℝ) : Prop :=
  ∀ (i : Label) (r : ℕ), ∃ X : Expr, X.span ≤ extent i+r ∧ ∀ p : ℕ,
    ‖D i - π X‖ * ((r:ℝ)+1)^p ≤ 2*d p*((extent i:ℝ)+1)^4

/-- Simultaneous norm approximation on the plane and arbitrarily large tori. -/
def FromTori (Q : Input) (x y m : ℝ) (K : Triple) (d : ℕ → ℝ)
    (π : Expr → E →L[ℂ] E) (D : Label → E →L[ℂ] E) : Prop :=
  ∀ (I : Finset Label) (ε : ℝ), 0 < ε → ∃ X : Label → Expr,
    (∀ i ∈ I, ‖D i - π (X i)‖ ≤ ε) ∧
    ∀ N : ℕ, ∃ (L : ℕ) (_ : NeZero L), N ≤ L ∧ Even L ∧ ∃ A,
      Follows (homotopy Q x y m K L) A d ∧
      ∀ i ∈ I, ‖dress (A 1) (leg L i) - (X i).eval ⟨L,0,false⟩‖ ≤ ε

/-- Physical blocks of plane Majorana words. -/
def SpinCAR (Q : Input) (x y m : ℝ) (K : Triple) : Prop :=
  ∃ d : ℕ → ℝ, (∀ p, 0 ≤ d p) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (π : Expr → E →L[ℂ] E) (Ω : E), CyclicSpin Q π Ω →
      ∃ D : Label → E →L[ℂ] E,
        (∀ i, D i ∈ unitary (E →L[ℂ] E)) ∧
        (∀ i j, i ≠ j → star (D i) * D j = -(star (D j) * D i)) ∧
        LocalLegs π D d ∧ FromTori Q x y m K d π D ∧
        Clifford D Ω (occupied x y m) ∧
        ∀ l, inner ℂ Ω (evenWord D l Ω) = QuasiFree.wick (pairing (occupied x y m)) l

end BulkCAR

/-! ## Theorem I -/

namespace Claim
open Filter
open scoped MatrixOrder

open Topology
open WeakSpin Continuation Effective Bloch Paths Thermal SpinLimit SpectralGap

def Window (ρ : ℝ) (X : Triple) := ∀ i, |X i-1| < ρ

def Calibration (ρ : ℝ) (g : Triple → ℝ) : Prop :=
  0 < ρ ∧ ρ ≤ 1/80 ∧ 61178/100 ≤ g 1 ∧ g 1 ≤ 61226/100 ∧
  4 * nodeFactor 1 = 6 * Real.sqrt 3 ∧
  (∀ X, Window ρ X →
    0 < g X ∧ 61078/100 ≤ g X * X 2^2 ∧ g X * X 2^2 ≤ 61326/100 ∧
    1 ≤ nodeFactor X ∧ nodeFactor X ≤ 3 ∧
    ∃ z w : ℂ, ‖z‖ = 1 ∧ ‖w‖ = 1 ∧ f (ratio X 0) (ratio X 1) z w = 0 ∧
      |S z w| = nodeFactor X) ∧
  ∃ D : ℝ, 0 < D ∧ ∀ X Y, Window ρ X → Window ρ Y → |g X-g Y| ≤ D*dist X Y

/-- Fixed couplings, then large even tori. -/
def FiniteBand (Q : Input) (M e : ℝ) : Prop :=
  0 < M ∧ ∃ a F : ℝ, 0 < a ∧ 0 < F ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L →
    SpinBand (Q.H L) Q.energy a F ∧ Separated (Q.H L) M e

def Plane (Q : Input) (M : ℝ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (_ : CompleteSpace E) (π : Expr → E →L[ℂ] E) (Ω : E) (H : E →ₗ.[ℂ] E),
    BulkCAR.CyclicSpin Q π Ω ∧
    IsSelfAdjoint H ∧ (Ω,0) ∈ H.graph ∧
    (∀ X u v, (u,v) ∈ H.graph → (π X u,π (derivation Q X) u + π X v) ∈ H.graph) ∧
    (∀ u v, (u,v) ∈ H.graph →
      M/2 * (‖u‖^2 - ‖inner ℂ Ω u‖^2) ≤ (inner ℂ u v).re) ∧
    (∀ u, (u,0) ∈ H.graph → u = inner ℂ Ω u • Ω) ∧
    ∀ z : ℂ, z ≠ 0 → z.re < M/2 → Inverse H.graph (M/2) z

/-- Quasi-local transport from the reference spin model. -/
def Road (Q : Input) (μ : ℝ) (x y m : ℝ) (B : Triple) : Prop :=
  0 < Q.unit ∧ Near x ∧ Near y ∧ BulkLimit Q x y m B ∧
  ∃ d : ℕ → ℝ, (∀ n, 0 ≤ d n) ∧
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L →
      let M := homotopy Q x y m B L
      Continuous M ∧ M 0 = Q.unit • exactH L x y m ∧ M 1 = Q.H L ∧
      (∀ s : Cell L → ℝ, Slow s →
        (rampH Q x y m B s).IsHermitian ∧
        μ/2 ≤ E (rampH Q x y m B s) 4 - E (rampH Q x y m B s) 3) ∧
      (∃ A, Follows M A d) ∧ Sheets (occupied x y m) M

/-- Band actions represented by spin operators on the strip normal to a.
The correction to exact band preservation is small in operator norm. -/
def StripAction (P X : Obs L) (a : Bool) (r : ℝ) (C : ℕ → ℝ) : Prop :=
  ∃ V Y : Obs L, V.IsHermitian ∧ V*P = X ∧ P*V = X ∧ Y.IsHermitian ∧ ‖Y‖ ≤ r ∧
    (∀ i : Site L, 5*Nat.sqrt L+2 < ringDist 0 (if a then i.1.2 else i.1.1) →
      ∀ b, Commute Y (σ i b)) ∧
    ∀ k : ℕ, ‖V-Y‖*((L:ℝ)+1)^k ≤ C k

/-- Ising fusion and crossing relations on the same microscopic spin band. -/
def Fusion (Q : Input) : Prop :=
  ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L →
    (∃ D, Diagonalizes (Q.H L) D) ∧ ∀ D, Diagonalizes (Q.H L) D →
    ∃ F S : Bool → Obs L, ∀ a,
      StripAction (band D) (F a) a 1 C ∧ StripAction (band D) (S a) a (Real.sqrt 2) C ∧
      F a*F a = band D ∧ F a*S a = S a ∧ S a*F a = S a ∧ S a*S a = band D + F a ∧
      F a*S (!a) = -(S (!a)*F a) ∧ F a*S (!a) ≠ 0

def Phase (Q : Input) (M e σ : ℝ) : Prop :=
  FiniteBand Q M e ∧ Plane Q M ∧
  ∃ (x y m : ℝ) (B : Triple), 0 < m*σ ∧
    Effective.line x y m σ ∧ Road Q M x y m B ∧ WickLimit Q x y m B ∧
    BulkCAR.FullWick Q x y m B ∧ BulkCAR.SpinCAR Q x y m B ∧ Fusion Q

def signedMass (g : Triple → ℝ) (Q : Input) :=
  Q.κ / Q.energy + g Q.axes * Coupled.product Q.h / Q.energy^3

def mixedMass (g : Triple → ℝ) (Q : Input) :=
  Q.energy * (4 * |signedMass g Q| * nodeFactor Q.axes)

def magneticMass (g : Triple → ℝ) (Q : Input) :=
  4 * nodeFactor Q.axes * g Q.axes * |Coupled.product Q.h| / Q.energy^2

/-- Cancellation to orders below four. -/
def Mixed (ρ : ℝ) (g : Triple → ℝ) : Prop :=
  ∀ c r τ : ℝ, 0 < c → 3 ≤ r → 0 < τ → τ < 4/r-1 →
  ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ q : ℝ, 0 < q → q < δ →
    ∀ Q : Input, 0 < Q.energy → Window ρ Q.axes → Q.q ≤ q → c*q^r ≤ |signedMass g Q| →
      Phase Q (mixedMass g Q) (A * |signedMass g Q| ^ τ) (signedMass g Q)

/-- Uniform away from coordinate planes, including Heisenberg exchange. -/
def Magnetic (ρ : ℝ) (g : Triple → ℝ) : Prop :=
  ∀ C β η : ℝ, 0 ≤ C → 0 < β → 0 < η → η < 1 →
  ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ Q : Input,
    0 < Q.energy → Window ρ Q.axes → Q.κ = 0 → 0 < Q.amp → Q.amp < δ →
    β*Q.amp^3 ≤ |Coupled.product Q.field| → |Q.J| ≤ C*Q.energy*Q.amp →
      Phase Q (magneticMass g Q) (A * Q.amp^(1-η)) (Coupled.product Q.h)

/-- Either field sign in each fixed admissible direction. -/
def Directions (ρ : ℝ) (g : Triple → ℝ) : Prop :=
  ∀ (C η : ℝ) (v : Triple), 0 ≤ C → Coupled.product v ≠ 0 → 0 < η → η < 1 →
  ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ Q : Input,
    0 < Q.energy → Window ρ Q.axes → Q.κ = 0 → ∀ t : ℝ, t ≠ 0 → Q.h = t • v →
    |Q.J| ≤ C*Q.energy*Q.amp → Q.amp < δ →
      Phase Q (magneticMass g Q) (A * Q.amp^(1-η)) (Coupled.product Q.h)

/-- All positive even tori, without any relation between size and coupling. -/
def fourthGap (Q : Input) (n : ℕ) : ℝ :=
  haveI : NeZero (n+1+(n+1)) := ⟨Nat.succ_ne_zero (n+1+n)⟩
  E (Q.H (n+1+(n+1))) 4 - E (Q.H (n+1+(n+1))) 3

/-- Opposite, explicitly prescribed changes to the three-spin term. -/
def bias (Q : Input) (b : ℝ) : Input :=
  {Q with κ := Q.κ + b*Q.energy*Q.q^3}

/-- Only microscopic spectra enter this energy. Both tori have side 2(n+1). -/
def contrast (Q : Input) (n : ℕ) :=
  (fourthGap (bias Q 27) n - fourthGap (bias Q (-27)) n)/2

def Spectroscopy (ρ : ℝ) (g : Triple → ℝ) : Prop :=
  (∀ η : ℝ, 0 < η → η < 1 → ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
    ∀ Q : Input, 0 < Q.energy → Window ρ Q.axes → 0 < Q.q → Q.q < δ →
    ∀ᶠ n in atTop, |contrast Q n - 4*Q.energy*nodeFactor Q.axes*signedMass g Q| ≤
      A*Q.energy*Q.q^(4-η)) ∧
  ∀ c r τ : ℝ, 0 < c → 3 ≤ r → 0 < τ → τ < 4/r-1 →
  ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ Q : Input,
    0 < Q.energy → Window ρ Q.axes → 0 < Q.q → Q.q < δ →
    (c*Q.q^r ≤ |signedMass g Q| ∨ (∃ᶠ n in atTop, c*Q.energy*Q.q^r ≤ |contrast Q n|)) →
    ∀ᶠ n in atTop, 0 < contrast Q n * signedMass g Q ∧
      |fourthGap Q n / |contrast Q n| - 1| ≤ A * |signedMass g Q|^τ ∧
      Phase Q (mixedMass g Q) (A * |signedMass g Q|^τ) (contrast Q n)

def TheoremI : Prop :=
  ∃ (ρ : ℝ) (g : Triple → ℝ), Calibration ρ g ∧ Mixed ρ g ∧
    Magnetic ρ g ∧ Directions ρ g ∧ Spectroscopy ρ g

end Claim

/- Independent statement slot for Comparator. Solution does not import Challenge. -/
private axiom requested_statement : Claim.TheoremI

/-- Theorem I and its mixed-mass extension, in the Pauli convention. -/
theorem theorem_I : Claim.TheoremI := requested_statement

end Kitaev
