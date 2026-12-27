module

public import Chiral.SpokeOrigin
public import Chiral.SpokeStar

/-!
# Exact empty-channel property of kinetic and defect-resolvent columns
-/

@[expose] public section
noncomputable section

open Matrix hiding gram
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect.Spokes
open Filter Grid Wick Majorana Bath
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {a b c : Axis} {p q : ℝ → ℝ}

variable {d : Type} [Fintype d] [DecidableEq d]
variable {M : Submodule ℂ (Op d)} {A B P H J X Y R T : Op d}

variable {U : Site L → Op d} {i : Site L} {f : Site L → ℝ}
variable {C : Cell L → Op d} {s : Bool}

def branch (C : Cell L → Op d) (a : Axis) (s : Bool) (p : ℝ → ℝ) :=
  make C (wavelet a s p)

def emptyRay (C : Cell L → Op d) (a b : Axis) :=
  absent (fun p : ℝ → ℝ => make C (spare a b p))

theorem empty_ground (h : Modes T R P C) (a b : Axis) : R ∈ emptyRay C a b :=
  mem_iff.mpr fun _ => h.vac_make _

theorem empty_branch (h : Modes T R P C) (hab : a ≠ b) (s : Bool) (p : ℝ → ℝ) :
    Preserves (emptyRay C a b) (branch C a s p) := by
  apply anticommutes
  intro q
  change anti (star (make C (spare a b q))) (make C (wavelet a s p)) = 0
  rw [h.car_make,spare_perp L q p s hab,zero_smul]

theorem empty_adj (h : Modes T R P C) (a b : Axis) (w : Cell L → ℂ) :
    Preserves (emptyRay C a b) (star (make C w)) :=
  skew fun _ => h.skew_make _ _

theorem empty_sector (h : Modes T R P C) (hp : star P = P) (a b : Axis) :
    Preserves (emptyRay C a b) P := by
  apply commutes
  intro p
  have hs := congrArg star (h.fixed_make (spare a b p)).eq
  rw [star_mul,star_mul,hp] at hs
  exact hs.symm

theorem empty_kinetic (h : Modes T R P C) (ht : star T = T) (a b : Axis) :
    Preserves (emptyRay C a b) T := by
  apply commutators ht
  intro p
  refine ⟨raise p,?_⟩
  rw [← action_eq,h.action_make]
  congr 1
  funext k
  simp only [spare,wavelet,raise,energy_frac,Complex.ofReal_mul]
  ring

variable {G : Axis → Op d}

theorem empty_physical (hu : Legs U) (hf : Silent i f) (hab : a ≠ b)
    (h : Modes T R P (create U f i 2))
    (hs : StarSystem P T (arrow U f i) (linkAt U i) G) :
    let M := emptyRay (create U f i 2) a b
    Preserves M (metric T (linkAt U i)) ∧
    termZ (arrow U f i) (linkAt U i) G a * R ∈ M := by
  let M := emptyRay (create U f i 2) a b
  have ha : Preserves M (arrow U f i) := anticommutes (spare_endpoint hu hf hab false)
  have hw : Preserves M (arrow U f i * linkAt U i a) :=
    anticommutes (spare_endpoint hu hf hab true)
  have he := ha.mul hw
  rw [← mul_assoc,hs.center.sq,one_mul] at he
  have ht := empty_kinetic h hs.tstar a b
  have hp := empty_sector h hs.proj.isSelfAdjoint.star_eq a b
  exact ⟨star_metric hs ht ha,(star_solution hs hp ht ha he) (empty_ground h a b)⟩

end Defect.Spokes
end Kitaev
