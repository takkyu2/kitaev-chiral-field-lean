module

public import Chiral.AxisAdjust

/-!
# Intertwining the three Pauli matrices at every site
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace AxisChange
open Filter Topology WeakSpin
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {a b : Axis}

theorem pivot_reflected {i j : Site L} (h : i ≠ j) (a b k : Axis) :
    Commute (pivot a b i) (reflected j k) := by
  unfold reflected
  split
  · exact (pivot_other h a b k).neg_right
  exact pivot_other h a b k

theorem word_action (h : a ≠ b) (i : Site L) (k : Axis) (l : List (Site L)) (hd : l.Nodup) :
    word l (pivot a b) * reflected i k =
      (if i ∈ l then σ i (Equiv.swap a b k) else reflected i k) * word l (pivot a b) := by
  induction l with
  | nil => simp [word]
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hd
    rw [show word (j :: l) (pivot a b) = pivot a b j * word l (pivot a b) from rfl,
      mul_assoc,ih hl,← mul_assoc,← mul_assoc]
    by_cases hji : j = i
    · subst j
      simp only [hj,ite_false,List.mem_cons,true_or,ite_true,pivot_action h]
    simp only [List.mem_cons,Ne.symm hji,false_or]
    split
    · rw [(pivot_other hji a b _).eq]
    rw [(pivot_reflected hji a b _).eq]

def allSites (L : ℕ) [NeZero L] (a b : Axis) : Obs L :=
  word Finset.univ.toList (pivot a b)

theorem all_action (h : a ≠ b) (i : Site L) (k : Axis) :
    allSites L a b * reflected i k = σ i (Equiv.swap a b k) * allSites L a b := by
  simpa [allSites] using word_action h i k _ (Finset.nodup_toList Finset.univ)

theorem all_invertible (h : a ≠ b) : IsUnit (allSites L a b) := by
  suffices ∀ l : List (Site L), IsUnit (word l (pivot a b)) from this _
  intro l
  induction l with
  | nil => exact isUnit_one
  | cons j l ih => exact (invertible h j).mul ih

theorem preserve_levels {d : Type} [Fintype d] [DecidableEq d] {U A B : Op d}
    (hu : IsUnit U) (he : U*A = B*U) : levels A = levels B := by
  obtain ⟨u,rfl⟩ := hu
  have hv : B.charpoly = A.charpoly := by
    calc
      B.charpoly = (↑u*A*(↑(u⁻¹):Op d)).charpoly := by rw [he,mul_assoc,Units.mul_inv,mul_one]
      _ = A.charpoly := by rw [charpoly_mul_comm,← mul_assoc,Units.inv_mul,one_mul]
  rw [levels,levels,hv]

end AxisChange
end Kitaev
