module

public import Chiral.Generator

/-!
# Trivializing a flat U(1) connection on a finite square
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Patch
open Matter FluxBound Bloch

variable {L : ℕ} [NeZero L]


abbrev Point (L : ℕ) := Cell L ⊕ Cell L
abbrev Field (L : ℕ) := Cell L → ℂ

def place (p : Cell L) (i j : ℕ) : Cell L := p + ((i : ZMod L),(j : ZMod L))

def base (r : Cell L) (d : ℕ) : Cell L := r - ((d : ZMod L),(d : ZMod L))

def cell : Point L → Cell L := Sum.elim id id

omit [NeZero L] in
theorem place_center (r : Cell L) (d : ℕ) : place (base r d) d d = r := by
  rw [place,base,sub_add_cancel]

omit [NeZero L] in
theorem place_h (p : Cell L) (i j : ℕ) : place p (i+1) j = place p i j + ex := by
  ext <;> simp [place,ex,add_assoc]

omit [NeZero L] in
theorem place_v (p : Cell L) (i j : ℕ) : place p i (j+1) = place p i j + ey := by
  ext <;> simp [place,ey,add_assoc]

omit [NeZero L] in
theorem place_injective {p : Cell L} {i j k l : ℕ} (hi : i < L) (hj : j < L)
    (hk : k < L) (hl : l < L) (he : place p i j = place p k l) : i = k ∧ j = l := by
  have h := add_left_cancel (show p + ((i:ZMod L),(j:ZMod L)) = p + ((k:ZMod L),(l:ZMod L))
    from he)
  have hx := congrArg (fun q : Cell L => q.1.val) h
  have hy := congrArg (fun q : Cell L => q.2.val) h
  exact ⟨by simpa [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hk] using hx,
    by simpa [ZMod.val_natCast_of_lt hj,ZMod.val_natCast_of_lt hl] using hy⟩

def FlatAt (a b : Field L) (p : Cell L) : Prop :=
  a p * b (p+ex) = b p * a (p+ey)

def Clear (a b : Field L) (p : Cell L) (n : ℕ) : Prop :=
  ∀ i j : ℕ, i < n → j < n → FlatAt a b (place p i j)

def UnitField (a : Field L) : Prop := ∀ r, ‖a r‖ = 1

def ratioField (a a' : Field L) (r : Cell L) := a' r * star (a r)

def path (a b : Field L) (p : Cell L) (i j : ℕ) :=
  (∏ t ∈ Finset.range i, a (place p t 0)) * ∏ t ∈ Finset.range j, b (place p i t)

variable {p : Cell L} {a a' b b' : Field L} {i j n : ℕ}

omit [NeZero L] in
theorem ratio_unit (ha : UnitField a) (ha' : UnitField a') :
    UnitField (ratioField a a') := by
  intro r
  simp [ratioField,ha r,ha' r]

omit [NeZero L] in
theorem path_unit (ha : UnitField a) (hb : UnitField b)
    (p : Cell L) (i j : ℕ) : ‖path a b p i j‖ = 1 := by
  simp [path,norm_prod,show ∀ r, ‖a r‖ = 1 from ha,show ∀ r, ‖b r‖ = 1 from hb]

omit [NeZero L] in
theorem path_v (a b : Field L) (p : Cell L) (i j : ℕ) :
    path a b p i (j+1) = path a b p i j * b (place p i j) := by
  simp [path,Finset.prod_range_succ,mul_assoc]

omit [NeZero L] in
theorem path_h (hc : Clear a b p n) (hi : i < n) (hj : j ≤ n) :
    path a b p (i+1) j = path a b p i j * a (place p i j) := by
  induction j with
  | zero => simp [path,Finset.prod_range_succ]
  | succ j ih =>
    rw [path_v,path_v,ih (by omega),place_h,place_v,mul_assoc,hc i j hi (by omega),mul_assoc]

omit [NeZero L] in
theorem along_forward (ha : UnitField a) (r : Cell L) :
    a r * ratioField a a' r = a' r := by
  rw [ratioField,mul_left_comm,scalar_phase _ (ha r),mul_one]

omit [NeZero L] in
theorem along_backward (ha' : UnitField a') (r : Cell L) :
    ratioField a a' r * star (a' r) = star (a r) := by
  rw [ratioField,mul_right_comm,scalar_phase _ (ha' r),one_mul]

def move (e : Cell L) (a : Field L) : Op (Cell L) :=
  Matrix.of fun r s => if s = r+e then a r else 0

theorem link_forward (e : Cell L) (a : Field L) (M : Op (Point L)) (r : Cell L) (c : Point L) :
    (link (move e a) * M) (.inl r) c = Complex.I * a r * M (.inr (r+e)) c := by
  simp [Matrix.mul_apply,Fintype.sum_sum_type,link,move,mul_ite,ite_mul]

theorem link_backward (e : Cell L) (a : Field L) (M : Op (Point L)) (r : Cell L) (c : Point L) :
    (link (move e a) * M) (.inr (r+e)) c = star (Complex.I * a r) * M (.inl r) c := by
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  simp only [link,fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.zero_apply,zero_mul,
    Finset.sum_const_zero,add_zero,star_eq_conjTranspose,conjTranspose_apply,
    Matrix.smul_apply,smul_eq_mul,move,Matrix.of_apply]
  rw [Finset.sum_eq_single r]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  simp

omit [NeZero L] in
theorem move_onsite : move 0 (fun _ : Cell L => 1) = 1 := by
  ext i j
  simp [move,Matrix.one_apply,eq_comm]

omit [NeZero L] in
theorem move_signed (e : Cell L) (u : Cell L → Bool) (z : ℂ) :
    move e (fun r => z * sg (u r)) = z • signedShift e u := by
  ext i j
  simp [move,shift_entry,mul_ite]

end Patch
end Kitaev
