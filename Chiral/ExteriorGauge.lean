module

public import Chiral.CleanCancel
public import Chiral.Agreement
public import Chiral.Layers

/-!
# One-particle action of the exterior rotation
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

open Patch (cell)
variable {L : ℕ} [NeZero L] {p q : Cell L} {r : ℕ} {T X : Obs L}

namespace Away

def gauge (h : Away p r T) := diagonal fun i => sign₂ (h.parityAt i)
def basic (h : Away p r T) := diagonal fun i => sign₂ (h.phase i)

theorem gauge_unit (h : Away p r T) : h.gauge ∈ unitary (Op (Pin L)) := by
  apply diag_unit
  intro i
  rw [sign₂]
  split <;> simp

theorem basic_unit (h : Away p r T) : h.basic ∈ unitary (Op (Cell L)) := by
  apply diag_unit
  intro i
  rw [sign₂]
  split <;> simp

theorem twice_basic (h : Away p r T) :
    twice h.basic = diagonal (fun i => sign₂ (h.phase (cell i))) := by
  ext (i|i) (j|j) <;> simp [twice,basic,diagonal_apply,cell]

theorem gauge_entry (h : Away p r T) (P : Op (Pin L)) (i j : Pin L) :
    dress h.gauge P i j = sign₂ (h.parityAt i) * P i j * sign₂ (h.parityAt j) := by
  rw [gauge,dress,star_eq_conjTranspose,diagonal_conjTranspose,mul_diagonal,
    diagonal_mul,Pi.star_apply,sign_star]

theorem form_action (h : Away p r T) (P : Op (Pin L)) :
    dress T (form leg P) = form leg (dress h.gauge P) := by
  have hd (l : Pin L → Obs L) : dress T (∑ i, l i) = ∑ i, dress T (l i) := by
    simp only [dress,Finset.mul_sum,Finset.sum_mul]
  have he (i) := cross_dress h.unit (h.on_leg i)
  have hs (i) : dress T (star (leg i)) = sign₂ (h.parityAt i) • star (leg i) := by
    rw [← Matter.dress_star,he,star_smul,sign_star]
  simp only [form_eq,dress_smul,hd,dress_mul h.unit,he,hs,h.gauge_entry,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ring

theorem sign_fix (h : Away p r T) (hx : Local (p,false) r X) (hu : X ∈ unitary (Obs L))
    {e : Bit} (he : Cross T X e) : sign₂ e = 1 := by
  have hn : X ≠ 0 := fun hz => zero_ne_one (by simpa [hz] using hu.2 : (0:Obs L) = 1)
  apply smul_left_injective ℂ hn
  change sign₂ e • X = (1:ℂ) • X
  rw [one_smul,← cross_dress h.unit he,h.fixes hx]

theorem inside_dimer (hq : rad p q ≤ r) : Local (p,false) r (az q) :=
  (Local.single (q,false) 2 hq).mul (Local.single (q,true) 2 hq)

theorem parity_inside (h : Away p r T) (i : Pin L) (hi : rad p (cell i) ≤ r) :
    sign₂ (h.parityAt i) = sign₂ (h.phase (cell i)) := by
  cases i with
  | inl u => rfl
  | inr u =>
    change sign₂ (h.phase u + h.flip u) = sign₂ (h.phase u)
    rw [sign₂_add,flip,h.sign_fix (inside_dimer hi) (az_reflect u).unit (h.dimers u).choose_spec,
      mul_one]

theorem edge_fix (h : Away p r T) (b : Bool) (hq : rad p q + 1 ≤ r) :
    sign₂ (h.edgeBit q b) = 1 := by
  have hv : rad p (q+step b) ≤ r :=
    (rad_triangle _ q _).trans ((Nat.add_le_add_left (rad_step q b) _).trans hq)
  apply h.sign_fix _ (link_unit _ _) (h.edges q b).choose_spec
  exact ((Local.single (q,false) _ (le_trans (Nat.le_succ _) hq)).mul
    (Local.single (q+step b,true) _ hv)).mul (inside_dimer hv)

end Away

end Shell
end Kitaev
