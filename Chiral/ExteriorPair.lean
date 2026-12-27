module

public import Chiral.OutsideAction
public import Chiral.FlatSector

/-!
# Transport flux along paths outside the observation region
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p q u v w : Cell L} {r : ℕ}

def Pairing (p : Cell L) (r : ℕ) (u v : Cell L) :=
  ∃ T, Away p r T ∧ ∀ s, Cross T (W s) (δ u s + δ v s)

namespace Pairing

theorem refl (p : Cell L) (r : ℕ) (u : Cell L) : Pairing p r u u :=
  ⟨1,Away.one _ _,fun _ => by simp⟩

theorem trans (h : Pairing p r u v) (k : Pairing p r v w) : Pairing p r u w := by
  obtain ⟨T,ht,he⟩ := h
  obtain ⟨U,hu,hf⟩ := k
  refine ⟨_,ht.mul hu,fun s => ?_⟩
  have hh := (he s).mul_left (hf s)
  rw [add_assoc,← add_assoc (δ v s),bit_pair,zero_add] at hh
  exact hh

theorem next (b : Bool) (hq : r < rad p (q+step b)) : Pairing p r q (q+step b) := by
  cases b
  · refine ⟨_,Away.spin hq 1,fun s => ?_⟩
    have he := sa_y_W (q+ex) s
    rw [δ_shift,add_comm (δ _ _)] at he
    exact he
  refine ⟨_,Away.spin hq 0,fun s => ?_⟩
  have he := sa_x_W (q+ey) s
  rw [δ_shift,add_comm (δ _ _)] at he
  exact he

theorem row (a : Bool) (hq : ∀ n : ℕ, r < rad p (q + lineCell L a n)) (n : ℕ) :
    Pairing p r q (q + lineCell L a n) := by
  induction n with
  | zero =>
    have he : lineCell L a 0 = 0 := by cases a <;> simp [lineCell]
    simpa [he] using refl p r q
  | succ n ih =>
    have ht := hq (n+1)
    rw [line_succ,← add_assoc] at ht ⊢
    exact ih.trans (next a ht)

theorem horiz (x y z : ZMod L) (hz : r < ringDist p.2 z) : Pairing p r (x,z) (y,z) := by
  have hh : ∀ n : ℕ, r < rad p ((x,z) + lineCell L false n) := by
    intro n
    apply lt_of_lt_of_le hz
    simp [rad,lineCell]
  simpa [lineCell] using row false hh (y-x).val

theorem vert (x y z : ZMod L) (hz : r < ringDist p.1 z) : Pairing p r (z,x) (z,y) := by
  have hh : ∀ n : ℕ, r < rad p ((z,x) + lineCell L true n) := by
    intro n
    apply lt_of_lt_of_le hz
    simp [rad,lineCell]
  simpa [lineCell] using row true hh (y-x).val

theorem to_cell (hu : Corner (p,false) r u) (hv : r < rad p v) : Pairing p r u v := by
  obtain ⟨x,y⟩ := u
  obtain ⟨z,w⟩ := v
  rcases lt_max_iff.mp hv with hd|hd
  · exact (horiz x z y hu.2).trans (vert y w z hd)
  exact (vert y w x hu.1).trans (horiz x z w hd)

end Pairing

end Shell
end Kitaev
