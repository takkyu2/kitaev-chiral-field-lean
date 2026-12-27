module

public import Chiral.FluxCost
public import Chiral.Parity

/-!
# Dressed paths, commuting spin loops and the central flux potential

The paths act in the original Pauli algebra. Their endpoints determine the
commutation signs. We resolve the identity even when joint eigenspaces vanish.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

def parity (L : ℕ) [NeZero L] : Obs L := word (cells L) az

section Paths

/-! ## Dressed bond operators in the physical Pauli algebra -/

namespace Paths

theorem axis_ne (a : Bool) : axis a ≠ 2 := by cases a <;> decide

section Links
variable {L : ℕ} [NeZero L]

theorem edge_reflect (r : Cell L) (a : Bool) : Reflection (edge r a) := two_reflect _ _ _ _
theorem link_unit (r : Cell L) (a : Bool) : link r a ∈ unitary (Obs L) :=
  (unitary _).mul_mem (edge_reflect _ _).unit (az_reflect _).unit

theorem edge_bond (r : Cell L) (a : Bool) :
    edge r a = pair (bond L r (axis a)) (axis a) := by cases a <;> rfl

theorem edge_az (r : Cell L) (a : Bool) (i : Cell L) :
    Cross (edge r a) (az i) (δ r i + δ (r+step a) i) :=
  (transverse_az (r,false) (axis_ne a) i).mul_left
    (transverse_az (r+step a,true) (axis_ne a) i)

theorem link_az (r : Cell L) (a : Bool) (i : Cell L) :
    Cross (link r a) (az i) (δ r i + δ (r+step a) i) :=
  (edge_az r a i).mul_left_comm (az_az _ _)

theorem edge_sign (r s : Cell L) (a b : Bool) :
    Cross (edge r a) (edge s b) (δ r s + δ (r+step a) (s+step b)) := by
  have h := ((sa_cross r s (axis a) (axis b)).mul_right_comm
    (sa_sb _ _ _ (axis b))).mul_left
    (Cross.comm_mul_right (sa_sb s (r+step a) (axis b) (axis a)).symm
      (sb_cross _ (s+step b) (axis a) (axis b)))
  by_cases e : a = b
  · subst b
    simpa [δ_shift,edge] using h
  have he : axis a ≠ axis b := by cases a <;> cases b <;> first | contradiction | decide
  simpa [show δ (axis a) (axis b) = 0 by simp [δ,he],edge] using h

def overlap {L : ℕ} (i j k l : Cell L) :=
  (δ i k + δ j k) + (δ i l + δ j l)

theorem link_sign (r s : Cell L) (a b : Bool) :
    Cross (link r a) (link s b) (overlap r (r+step a) s (s+step b)) := by
  have hh := ((edge_sign r s a b).mul_right (edge_az r a (s+step b))).mul_left
    ((edge_az s b (r+step a)).symm.mul_right_comm (az_az _ _))
  rw [δ_symm s (r+step a),δ_symm (s+step b) (r+step a)] at hh
  rw [show (δ r s + δ (r+step a) (s+step b) + (δ r (s+step b) + δ (r+step a) (s+step b)) +
    (δ (r+step a) s + δ (r+step a) (s+step b))) =
    overlap r (r+step a) s (s+step b) by
      unfold overlap
      have h (u v w t : Bit) : u+t+(v+t)+(w+t) = u+w+(v+t) := by decide +revert
      exact h _ _ _ _] at hh
  exact hh

theorem star_link (r : Cell L) (a : Bool) :
    star (link r a) = sign₂ (1 + δ r (r+step a)) • link r a := by
  have ha : star (az (r+step a)) = az (r+step a) := (az_reflect _).herm.eq
  have he : star (edge r a) = edge r a := (edge_reflect _ _).herm.eq
  rw [link,star_mul,ha,he]
  have h := (edge_az r a (r+step a)).symm
  rw [δ_self,add_comm _ (1 : Bit)] at h
  exact h

end Links
end Paths

namespace Paths
section Paths
variable {L : ℕ} [NeZero L] {i j k l m : Cell L} {A B : Obs L}

/-- A path is recorded by its endpoints and its operator. Reverse edges and
overall signs are allowed. The endpoints, not the route, determine all signs
against a second path or a dimer check. -/
inductive Path : Cell L → Cell L → Obs L → Prop
  | refl (i : Cell L) : Path i i 1
  | single (i : Cell L) (a : Bool) : Path i (i+step a) (link i a)
  | join {i j k : Cell L} {A B : Obs L} : Path i j A → Path j k B → Path i k (A*B)
  | rev {i j : Cell L} {A : Obs L} : Path i j A → Path j i A
  | neg {i j : Cell L} {A : Obs L} : Path i j A → Path i j (-A)

theorem Path.unit (h : Path i j A) : A ∈ unitary (Obs L) := by
  induction h with
  | refl => exact (unitary _).one_mem
  | single => exact link_unit _ _
  | join _ _ ha hb => exact (unitary _).mul_mem ha hb
  | rev _ h => exact h
  | neg _ h =>
    constructor
    · rw [star_neg,neg_mul_neg,h.1]
    rw [star_neg,neg_mul_neg,h.2]

theorem Path.dimer (h : Path i j A) (r : Cell L) : Cross A (az r) (δ i r + δ j r) := by
  induction h with
  | refl => simp
  | single => exact link_az _ _ _
  | join _ _ ha hb =>
    have he : ∀ a b c : Bit, (a+b)+(b+c) = a+c := by decide
    simpa only [he] using ha.mul_left hb
  | rev _ h => rw [add_comm]; exact h
  | neg _ h =>
    have hh := (h.symm.smul_right (-1)).symm
    rwa [neg_one_smul] at hh

omit [NeZero L] in
theorem overlap_flip (i j k l : Cell L) : overlap j i k l = overlap i j k l := by
  unfold overlap; abel

omit [NeZero L] in
theorem overlap_symm (i j k l : Cell L) : overlap k l i j = overlap i j k l := by
  unfold overlap
  rw [δ_symm k i,δ_symm l i,δ_symm k j,δ_symm l j]
  abel

omit [NeZero L] in
theorem overlap_add (i j k l m : Cell L) :
    overlap i j l m + overlap j k l m = overlap i k l m := by
  have h : ∀ a b c d : Bit, (a+b)+(c+d) = (a+c)+(b+d) := by decide
  have he : ∀ a b c : Bit, (a+b)+(b+c) = a+c := by decide
  unfold overlap
  rw [h,he,he]

theorem Path.edge_cross (h : Path i j A) (s : Cell L) (b : Bool) :
    Cross A (link s b) (overlap i j s (s+step b)) := by
  induction h with
  | refl => simp [overlap]
  | single => exact link_sign _ _ _ _
  | join _ _ ha hb => simpa only [overlap_add] using ha.mul_left hb
  | rev _ h => rw [overlap_flip]; exact h
  | neg _ h => simpa only [neg_one_smul] using (h.symm.smul_right (-1)).symm

theorem Path.cross (ha : Path i j A) (hb : Path k l B) : Cross A B (overlap i j k l) := by
  induction ha with
  | refl => simp [overlap]
  | single => rw [overlap_symm]; exact (hb.edge_cross _ _).symm
  | join _ _ ha hb => simpa only [overlap_add] using ha.mul_left hb
  | rev _ h => rw [overlap_flip]; exact h
  | neg _ h => simpa only [neg_one_smul] using (h.symm.smul_right (-1)).symm

omit [NeZero L] in
theorem turn_sign (i j k : Cell L) :
    (1 + δ j k) + ((1 + δ i j) + overlap j k i j) = 1 + δ i k := by
  unfold overlap
  rw [δ_symm j i, δ_symm k i,δ_self, δ_symm k j]
  have he : ∀ a b c : Bit, 1+a+(1+b+(b+c+(1+a))) = 1+c := by decide
  exact he _ _ _

theorem Path.adjoint (h : Path i j A) : star A = sign₂ (1+δ i j) • A := by
  induction h with
  | refl => simp
  | single => exact star_link _ _
  | @join i j k A B ha hb h₁ h₂ =>
    rw [star_mul,h₁,h₂, Matrix.smul_mul,Matrix.mul_smul, hb.cross ha, smul_smul,smul_smul,
      ← sign₂_add,← sign₂_add,add_assoc (1+δ j k),turn_sign]
  | rev _ h => rw [δ_symm]; exact h
  | neg _ h => rw [star_neg,h,smul_neg]

theorem Path.reverse (h : Path i j A) : Path j i (star A) := by
  rw [h.adjoint,sign₂]
  split
  · rw [one_smul]; exact h.rev
  rw [neg_one_smul]; exact h.rev.neg

theorem Path.loop (h : Path i i A) : Reflection A := by
  have he : star A = A := by rw [h.adjoint,δ_self,bit_pair,sign₂_zero,one_smul]
  exact ⟨he,by simpa only [he] using h.unit.1⟩

theorem Path.comm (h : Path i i A) (hb : Path k l B) : Commute A B := by
  simpa [overlap] using h.cross hb

theorem Path.parity_comm (h : Path i j A) : Commute A (parity L) := by
  have hh := cross_word (cells L) (fun r => δ i r + δ j r) (fun r _ => h.dimer r)
  simpa [parity,cells,← List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.sum_add_distrib,δ] using hh

end Paths
end Paths

namespace Paths
section Routes
variable {L : ℕ} [NeZero L] {i j : Cell L} {A : Obs L}

theorem walk (i : Cell L) (a : Bool) (n : ℕ) :
    ∃ A, Path i (i + n • step a) A := by
  induction n with
  | zero => rw [zero_smul, add_zero]; exact ⟨_,Path.refl _⟩
  | succ n ih =>
    obtain ⟨A,h⟩ := ih
    rw [succ_nsmul,← add_assoc]
    exact ⟨_,h.join (Path.single _ _)⟩

theorem reach (r : Cell L) : ∃ A, Path 0 r A := by
  obtain ⟨x,y⟩ := r
  obtain ⟨A,h⟩ := walk (0 : Cell L) false x.val
  obtain ⟨B,k⟩ := walk ((0 : Cell L) + x.val • step false) true y.val
  have he : 0 + x.val • (step false : Cell L) + y.val • step true = (x,y) := by
    ext <;> simp [step,ex,ey,nsmul_eq_mul]
  exact ⟨_,he ▸ h.join k⟩

/-- A fixed route for each vertex, used only in constructing the joint spectral resolution. -/
def stem (r : Cell L) := (reach r).choose

theorem stem_path (r : Cell L) : Path 0 r (stem r) := (reach r).choose_spec

def loop (r : Cell L) (a : Bool) :=
  stem r * link r a * star (stem (r+step a))

theorem loop_path (r : Cell L) (a : Bool) : Path 0 0 (loop r a) :=
  ((stem_path _).join (Path.single r a)).join (stem_path _).reverse

def loopCheck (i : Site L) := loop i.1 i.2

theorem loop_checks (L : ℕ) [NeZero L] : Checks (loopCheck (L := L)) :=
  ⟨fun _ => (loop_path _ _).loop,fun _ _ => (loop_path _ _).comm (loop_path _ _)⟩

theorem link_from_loop (r : Cell L) (a : Bool) :
    star (stem r) * loop r a * stem (r+step a) = link r a := by
  rw [loop,← mul_assoc,← mul_assoc,(stem_path _).unit.1,one_mul,
    mul_assoc,(stem_path _).unit.1,mul_one]

end Routes
end Paths

end Paths

section Plaquettes

/-! ## Product around a single square -/

namespace Paths
open Complex
variable {L : ℕ} [NeZero L]

def side (s : Cell L) (a : Axis) := sa s 2 * sb s a

theorem link_x (r : Cell L) :
    link r false = (-I) • (sa r 0 * side (r+ex) 1) := by
  let s := r+ex
  have he : sb s 0 * sb s 2 = (-I) • sb s 1 := by
    rw [neg_smul]; exact σ_countercyclic (s,true) 2
  simp only [link,edge,step,axis,Bool.false_eq_true,ite_false,az,side]
  rw [mul_assoc,(sa_sb s s 2 0).symm.left_comm,he, Matrix.mul_smul,Matrix.mul_smul]

theorem link_y (r : Cell L) :
    link r true = I • (sa r 1 * side (r+ey) 0) := by
  let s := r+ey
  have he : sb s 1 * sb s 2 = I • sb s 0 := σ_cyclic (s,true) 1
  simp only [link,edge,step,axis,ite_true,az,side]
  rw [mul_assoc,(sa_sb s s 2 1).symm.left_comm,he, Matrix.mul_smul,Matrix.mul_smul]

theorem side_y (s : Cell L) : side s 1 * sa s 1 = (-I) • (sb s 1 * sa s 0) := by
  have he : sa s 2 * sa s 1 = (-I) • sa s 0 := by
    rw [neg_smul]; exact σ_countercyclic (s,false) 1
  rw [side,(sa_sb _ _ _ _).eq,mul_assoc,he,Matrix.mul_smul]

theorem side_x (s : Cell L) : side s 0 * sa s 0 = I • (sa s 1 * sb s 0) := by
  have he : sa s 2 * sa s 0 = I • sa s 1 := σ_cyclic (s,false) 2
  rw [side,(sa_sb _ _ _ _).symm.right_comm,he,Matrix.smul_mul]

theorem side_both (s : Cell L) : side s 0 * side s 1 = I • sb s 2 := by
  have he : sb s 0 * sb s 1 = I • sb s 2 := σ_cyclic (s,true) 0
  rw [side,side,(sa_sb _ _ _ _).symm.mul_mul_mul_comm,show sa s 2 * sa s 2 = 1 from σ_sq _ _,one_mul,he]

theorem xy (r : Cell L) :
    link r false * link (r+ex) true =
      (-I) • ((sa r 0 * (sb (r+ex) 1 * sa (r+ex) 0)) * side (r+diagStep) 0) := by
  rw [link_x,link_y,Matrix.smul_mul,Matrix.mul_smul,smul_smul,neg_mul,I_mul_I,neg_neg,one_smul,
    ← mul_assoc,mul_assoc _ (side _ _),side_y,Matrix.mul_smul, Matrix.smul_mul,
    diagStep,add_assoc r]

theorem yx (r : Cell L) :
    link r true * link (r+ey) false =
      I • ((sa r 1 * (sa (r+ey) 1 * sb (r+ey) 0)) * side (r+diagStep) 1) := by
  rw [link_y,link_x,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_neg,I_mul_I,neg_neg,one_smul,
    ← mul_assoc,mul_assoc _ (side _ _),side_x,Matrix.mul_smul,Matrix.smul_mul,
    diagStep,add_assoc r ey ex,add_comm ey ex]

theorem plaquette (hL : 2 ≤ L) (r : Cell L) :
    (link r false * link (r+ex) true) * star (link r true * link (r+ey) false) = W r := by
  let A := sb (r+ex) 1 * sa (r+ex) 0
  let B := sa (r+ey) 1 * sb (r+ey) 0
  let C := sb (r+diagStep) 2
  have hb : star B = B := (ty_reflect _).herm.eq
  have hs : star (side (r+diagStep) 1) = side (r+diagStep) 1 := (two_reflect _ _ _ _).herm.eq
  have hy : star (sa r 1) = sa r 1 := (σ_hermitian _ _).eq
  have h₁ : Commute A (sa r 1) := (sa_sb _ _ _ _).symm.mul_left
    (σ_commute (by simp [ex_ne hL]) _ _)
  have h₂ : Commute B (sa r 1) := (sa_same _ _ _).mul_left (sa_sb _ _ _ _).symm
  have h₃ : Commute C (sa r 1) := (sa_sb _ _ _ _).symm
  have hz : sa r 0 * sa r 1 = I • sa r 2 := σ_cyclic (r,false) 0
  rw [xy,yx,W_hexagon hL]
  change (-I) • (sa r 0 * A * side (r+diagStep) 0) *
    star (I • (sa r 1 * B * side (r+diagStep) 1)) = (sa r 2 * A) * (C * B)
  rw [star_smul,star_def,conj_I,star_mul,hs,star_mul,hb,hy, Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,neg_mul_neg,I_mul_I,neg_one_smul,← mul_assoc _ (side _ 1) (B * sa r 1), mul_assoc _ (side _ 0) (side _ 1),
    side_both, Matrix.mul_smul,Matrix.smul_mul]
  change -(I • (sa r 0 * A * C * (B * sa r 1))) = _
  rw [h₂.eq,← mul_assoc _ (sa r 1) B]
  rw [h₃.right_comm,h₁.right_comm,hz,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,
    smul_smul,I_mul_I,neg_one_smul,neg_neg,mul_assoc _ C B]

end Paths

namespace Paths
variable {L : ℕ} [NeZero L] {A : Obs L} {i j : Cell L}

theorem pair_path (r : Cell L) (a b : Bool) :
    Path r (r+(step a+step b)) (link r a * link (r+step a) b) := by
  rw [← add_assoc]
  exact (Path.single _ _).join (Path.single _ _)

theorem yx_path (r : Cell L) :
    Path r (r+diagStep) (link r true * link (r+ey) false) := by
  rw [diagStep,add_comm ex ey]
  exact pair_path r true false

theorem W_path (hL : 2 ≤ L) (r : Cell L) : Path r r (W r) := by
  rw [← plaquette hL]
  exact (pair_path _ false true).join (yx_path r).reverse

theorem path_W (hL : 2 ≤ L) (h : Path i j A) (r : Cell L) :
    Commute A (W r) := ((W_path hL _).comm h).symm

theorem loop_pair (r : Cell L) (a b : Bool) :
    loop r a * loop (r+step a) b =
      stem r * (link r a * link (r+step a) b) * star (stem (r+(step a+step b))) := by
  rw [loop,loop,← mul_assoc,← mul_assoc,← mul_assoc,
    mul_assoc (stem r * link r a) (star (stem (r+step a))), (stem_path _).unit.1,
    mul_one, mul_assoc (stem r),add_assoc r]

theorem loop_face (hL : 2 ≤ L) (r : Cell L) :
    (loop r false * loop (r+ex) true) * (loop r true * loop (r+ey) false) = W r := by
  have hh : star (loop r true * loop (r+ey) false) = loop r true * loop (r+ey) false :=
    ((loop_path r true).join (loop_path (r+ey) false)).loop.herm.eq
  have hx : loop r false * loop (r+ex) true =
      stem r * (link r false * link (r+ex) true) * star (stem (r+diagStep)) :=
    loop_pair r false true
  have hy : loop r true * loop (r+ey) false =
      stem r * (link r true * link (r+ey) false) * star (stem (r+diagStep)) := by
    rw [diagStep,add_comm ex ey]
    exact loop_pair r true false
  rw [← hh,hx,hy,star_mul,star_star,star_mul,
    ← mul_assoc _ (stem (r+diagStep)), mul_assoc _ (star (stem (r+diagStep))) (stem _),
    (stem_path _).unit.1,mul_one,← mul_assoc, mul_assoc (stem r),plaquette hL,
    (path_W hL (stem_path _) _).eq,mul_assoc,(stem_path _).unit.2,mul_one]

end Paths

end Plaquettes

section Joint

/-! ## Simultaneous spectral resolution of a finite family of checks -/

open FluxBound (sg sg_star sg_mul)

section Joint
variable {ι d : Type} [Fintype d] [DecidableEq d] {f : ι → Op d}
  {A B : Op d}

def signed (f : ι → Op d) (g : ι → Bool) (i : ι) : Op d := sg (g i) • f i

omit [Fintype d] [DecidableEq d] in
theorem signed_false (f : ι → Op d) {g : ι → Bool} {i : ι} (h : g i = false) :
    signed f g i = f i := by simp [signed,h,sg]

omit [Fintype d] [DecidableEq d] in
theorem signed_true (f : ι → Op d) {g : ι → Bool} {i : ι} (h : g i = true) :
    signed f g i = -f i := by simp [signed,h,sg]

theorem Checks.signed_checks (hf : Checks f) (g : ι → Bool) : Checks (signed f g) := by
  constructor
  · intro i
    cases h : g i
    · rw [signed_false _ h]; exact hf.reflect _
    rw [signed_true _ h]; exact (hf.reflect _).neg
  intro i k
  exact ((hf.commute i k).smul_left _).smul_right _

theorem vacuum_congr {u v : ι → Op d} {l : List ι} (h : ∀ i ∈ l, u i = v i) :
    vacuum l u = vacuum l v :=
  word_congr fun i hi => congrArg accept (h i hi)

variable [Fintype ι]

def joint (f : ι → Op d) (g : ι → Bool) :=
  vacuum (Finset.univ : Finset ι).toList (signed f g)

theorem Checks.joint_proj (hf : Checks f) (g : ι → Bool) : IsStarProjection (joint f g) :=
  (hf.signed_checks g).proj _

theorem Checks.joint_left (hf : Checks f) (g : ι → Bool) (i : ι) :
    f i * joint f g = sg (g i) • joint f g := by
  have he : signed f g i * joint f g = joint f g :=
    (hf.signed_checks g).fixed (by simp)
  cases h : g i
  · rw [signed_false _ h] at he
    simpa [sg] using he
  rw [signed_true _ h, neg_mul] at he
  simpa [sg] using neg_eq_iff_eq_neg.mp he

theorem joint_commute {g : ι → Bool} (h : ∀ i, Commute A (f i)) :
    Commute A (joint f g) := vacuum_commute fun i _ => (h i).smul_right _

theorem Checks.joint_right (hf : Checks f) (g : ι → Bool) (i : ι) :
    joint f g * f i = sg (g i) • joint f g :=
  (joint_commute (hf.commute i)).symm.eq.trans (hf.joint_left _ _)

theorem Checks.joint_orthogonal (hf : Checks f) {g k : ι → Bool} (hn : g ≠ k) :
    joint f g * joint f k = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have he := mul_assoc (joint f g) (f i) (joint f k)
  rw [hf.joint_left, hf.joint_right, Matrix.smul_mul, Matrix.mul_smul] at he
  apply neg_matrix_eq_self
  cases h : g i <;> cases h' : k i <;> simp [sg,h,h'] at hi he
  · exact he.symm
  exact he

variable [DecidableEq ι]

omit [Fintype ι] in
theorem joint_detect (f : ι → Op d) (ha : A ≠ 0) (l : List ι) (hl : l.Nodup) :
    ∃ g, vacuum l (signed f g) * A ≠ 0 := by
  induction l with
  | nil => exact ⟨fun _ => false,by simpa⟩
  | cons i l ih =>
    obtain ⟨hi,hh⟩ := List.nodup_cons.mp hl
    obtain ⟨g,hg⟩ := ih hh
    let S := vacuum l (signed f g) * A
    have he (b : Bool) :
        vacuum (i::l) (signed f (Function.update g i b)) * A =
        accept (sg b • f i) * S := by
      have hu : vacuum l (signed f (Function.update g i b)) = vacuum l (signed f g) := by
        apply vacuum_congr
        intro j hj
        have hji : j ≠ i := by rintro rfl; contradiction
        simp [signed, hji]
      rw [vacuum_cons,hu,mul_assoc]
      simp [signed, S]
    by_cases h : accept (f i) * S = 0
    · refine ⟨Function.update g i true, ?_⟩
      rw [he]
      have hh' : reject (f i) * S = S := by rw [reject_eq,sub_mul,one_mul,h,sub_zero]
      rw [show sg true = -1 from rfl,neg_one_smul]
      change reject (f i) * S ≠ 0
      rw [hh']
      exact hg
    refine ⟨Function.update g i false,?_⟩
    rw [he,show sg false = 1 from rfl,one_smul]
    exact h

theorem Checks.joint_sum (hf : Checks f) : ∑ g, joint f g = 1 := by
  by_contra hn
  obtain ⟨g,hg⟩ := joint_detect f (sub_ne_zero.mpr hn) Finset.univ.toList (Finset.nodup_toList _)
  change joint f g * ((∑ g, joint f g) - 1) ≠ 0 at hg
  rw [mul_sub,mul_one,Finset.mul_sum,Finset.sum_eq_single g] at hg
  · rw [(hf.joint_proj g).isIdempotentElem.eq,sub_self] at hg
    contradiction
  · exact fun k _ h => hf.joint_orthogonal (Ne.symm h)
  · simp

end Joint

/-! ## Scalar functional calculus on joint eigenspaces -/

open scoped MatrixOrder

section Center
variable {ι d : Type} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
  {f : ι → Op d} {A B : Op d}

def center (f : ι → Op d) (v : (ι → Bool) → ℂ) :=
  ∑ g, v g • joint f g

theorem Checks.joint_ext (hf : Checks f) (h : ∀ g, A * joint f g = B * joint f g) :
    A = B := by simpa only [← Finset.mul_sum,hf.joint_sum,mul_one] using
      Finset.sum_congr (s₁ := Finset.univ) rfl fun g _ => h g

theorem Checks.center_right (hf : Checks f) (v : (ι → Bool) → ℂ) (g : ι → Bool) :
    center f v * joint f g = v g • joint f g := by
  rw [center,Finset.sum_mul,Finset.sum_eq_single g]
  · rw [Matrix.smul_mul,(hf.joint_proj g).isIdempotentElem.eq]
  · intro k _ hk
    rw [Matrix.smul_mul,hf.joint_orthogonal hk,smul_zero]
  · simp

theorem Checks.center_const (hf : Checks f) (z : ℂ) :
    center f (fun _ => z) = z • (1 : Op d) := by
  rw [center,← Finset.smul_sum,hf.joint_sum]

theorem Checks.center_apply (hf : Checks f) (i : ι) :
    center f (fun g => sg (g i)) = f i := by
  apply hf.joint_ext
  intro g
  rw [hf.center_right,hf.joint_left]

theorem Checks.center_mul (hf : Checks f) (v w : (ι → Bool) → ℂ) :
    center f (fun g => v g * w g) = center f v * center f w := by
  apply hf.joint_ext
  intro g
  rw [mul_assoc,hf.center_right,hf.center_right,Matrix.mul_smul,hf.center_right,smul_smul,mul_comm]

theorem Checks.center_star (hf : Checks f) (v : (ι → Bool) → ℂ) :
    center f (fun g => star (v g)) = star (center f v) := by
  rw [center,center,star_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [star_smul,(hf.joint_proj g).isSelfAdjoint]

theorem center_commute (v : (ι → Bool) → ℂ) (h : ∀ i, Commute A (f i)) :
    Commute A (center f v) :=
  Commute.sum_right _ _ _ fun _ _ => (joint_commute h).smul_right _

theorem Checks.center_center (hf : Checks f) (v w : (ι → Bool) → ℂ) :
    Commute (center f v) (center f w) := by
  unfold Commute SemiconjBy
  rw [← hf.center_mul,← hf.center_mul]
  exact congrArg (center f) (funext fun _ => mul_comm _ _)

theorem center_add (f : ι → Op d) (v w : (ι → Bool) → ℂ) :
    center f (fun g => v g + w g) = center f v + center f w := by
  simp only [center,add_smul,Finset.sum_add_distrib]

theorem center_sub (f : ι → Op d) (v w : (ι → Bool) → ℂ) :
    center f (fun g => v g - w g) = center f v - center f w := by
  simp only [center,sub_smul,Finset.sum_sub_distrib]

theorem center_smul (f : ι → Op d) (z : ℂ) (v : (ι → Bool) → ℂ) :
    center f (fun g => z * v g) = z • center f v := by
  simp only [center,Finset.smul_sum,smul_smul]

theorem center_sum {β : Type} (s : Finset β) (f : ι → Op d) (v : β → (ι → Bool) → ℂ) :
    center f (fun g => ∑ i ∈ s, v i g) = ∑ i ∈ s, center f (v i) := by
  simp only [center,Finset.sum_smul]
  rw [Finset.sum_comm]

theorem Checks.center_nonneg (hf : Checks f) {v : (ι → Bool) → ℂ} (h : ∀ g, 0 ≤ v g) :
    0 ≤ center f v := Finset.sum_nonneg fun g _ =>
  nonneg_iff_posSemidef.mpr ((nonneg_iff_posSemidef.mp (hf.joint_proj g).nonneg).smul (h g))

theorem Checks.center_le (hf : Checks f) {v w : (ι → Bool) → ℂ} (h : ∀ g, v g ≤ w g) :
    center f v ≤ center f w := by
  rw [← sub_nonneg, ← center_sub]
  exact hf.center_nonneg fun g => sub_nonneg.mpr (h g)

theorem Checks.center_norm (hf : Checks f) [Nonempty d] {v : (ι → Bool) → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ g, ‖v g‖ ≤ C) : ‖center f v‖ ≤ C := by
  have hs : star (center f v) * center f v ≤ (C^2 : ℝ) • (1 : Op d) := by
    rw [← hf.center_star,← hf.center_mul,← Complex.coe_smul,← hf.center_const]
    apply hf.center_le
    intro g
    rw [Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow]
    exact Complex.le_def.mpr ⟨by simpa only [Complex.ofReal_re] using
      (pow_le_pow_left₀ (norm_nonneg _) (h g) 2), by simp only [Complex.ofReal_im]⟩
  have hn := CStarAlgebra.norm_le_norm_of_le_of_nonneg hs (star_mul_self_nonneg _)
  rw [CStarRing.norm_star_mul_self,norm_smul,norm_one,mul_one,Real.norm_of_nonneg (sq_nonneg _)] at hn
  nlinarith

end Center

end Joint

section SpinLift

open FluxBound (sg)
/-! ## Physical lift of a matrix with entries in the loop algebra

Each summand is a spin path times a function of closed paths. No independence
of the loop labels and no enlargement of the spin Hilbert space is needed.
-/

namespace Paths
abbrev Gauge (L : ℕ) := Site L → Bool
abbrev Mat (L : ℕ) := Gauge L → Op (Cell L)

section Blocks
variable {L : ℕ} [NeZero L] {i j k l : Cell L} {A : Obs L}

def Z (a : Gauge L → ℂ) := center loopCheck a

theorem Path.comm_z (h : Path i j A) (a : Gauge L → ℂ) : Commute A (Z a) :=
  center_commute _ fun _ => ((loop_path _ _).comm h).symm

theorem z_dimer (a : Gauge L → ℂ) (i : Cell L) : Commute (Z a) (az i) := by
  apply Commute.symm
  apply center_commute
  intro k
  simpa [loopCheck] using ((loop_path k.1 k.2).dimer i).symm

theorem z_comm (a b : Gauge L → ℂ) : Commute (Z a) (Z b) :=
  (loop_checks _).center_center _ _

def segment (i j : Cell L) := star (stem i) * stem j

theorem segment_path (i j : Cell L) : Path i j (segment i j) :=
  (stem_path _).reverse.join (stem_path _)

@[simp] theorem segment_diag (i : Cell L) : segment i i = 1 := (stem_path _).unit.1

@[simp] theorem segment_mul (i j k : Cell L) : segment i j * segment j k = segment i k := by
  rw [segment,segment,segment,← mul_assoc,mul_assoc _ (stem j),(stem_path _).unit.2,mul_one]

def shift (L : ℕ) (a : Bool) : Mat L := fun g => signedShift (step a) (fun r => g (r,a))

end Blocks
end Paths

end SpinLift

section LoopEnergy

open FluxBound (sg sg_mul)
/-! ## Loop functions as physical potentials -/

namespace Paths
open scoped MatrixOrder
section Potential
variable {L : ℕ} [NeZero L]

def potential (L : ℕ) [NeZero L] : (Gauge L → ℝ) →ₗ[ℝ] Obs L where
  toFun v := Z fun g => v g
  map_add' v w := by
    simp only [Pi.add_apply,Complex.ofReal_add,Z,center_add]
  map_smul' z v := by
    simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Z,RingHom.id_apply]
    rw [← Complex.coe_smul]
    exact center_smul _ _ (fun g => v g)

theorem pot_eq (v : Gauge L → ℝ) : potential L v = center loopCheck (fun g => ↑(v g)) := rfl

theorem pot_const (v : ℝ) : potential L (fun _ => v) = v • 1 := by
  rw [pot_eq,(loop_checks L).center_const,Complex.coe_smul]

theorem pot_proj (v : Gauge L → ℝ) (g : Gauge L) :
    potential L v * joint loopCheck g = (v g) • joint loopCheck g := by
  rw [pot_eq,(loop_checks _).center_right,Complex.coe_smul]

theorem pot_herm (v : Gauge L → ℝ) : (potential L v).IsHermitian := by
  change star (potential L v) = _
  rw [pot_eq,← (loop_checks _).center_star]
  simp

theorem pot_mono {v w : Gauge L → ℝ} (h : ∀ g, v g ≤ w g) :
    potential L v ≤ potential L w :=
  (loop_checks L).center_le fun g => Complex.le_def.mpr ⟨h g,rfl⟩

theorem pot_norm {v : Gauge L → ℝ} {C : ℝ} (hc : 0 ≤ C) (h : ∀ g, |v g| ≤ C) :
    ‖potential L v‖ ≤ C := by
  rw [pot_eq]
  apply (loop_checks L).center_norm hc
  exact fun g => by simpa using h g

def nflux (g : Gauge L) : ℕ :=
  negativeFaces (fun i => g (i,false)) (fun i => g (i,true))

def mismatch (r : Cell L) (g : Gauge L) : ℝ :=
  if (g (r,false) ^^ g (r+ex,true)) = (g (r,true) ^^ g (r+ey,false)) then 0 else 1

theorem pot_face (hL : 2 ≤ L) (r : Cell L) : potential L (mismatch r) = reject (W r) := by
  have h := loop_checks L
  have hz (i : Cell L) (a : Bool) : loop i a = center loopCheck (fun g => sg (g (i,a))) :=
    (h.center_apply (i,a)).symm
  rw [pot_eq,reject,accept,← loop_face hL,hz,hz,hz,hz,← h.center_mul,← h.center_mul,
    ← h.center_mul,← sub_eq_add_neg]
  have he : (1 : Obs L) = center loopCheck (fun _ => 1) := by rw [h.center_const,one_smul]
  rw [he,← center_sub,← center_smul]
  apply congrArg (center _)
  funext g
  simp only [mismatch,sg_mul]
  generalize (g (r,false) ^^ g (r+ex,true)) = a
  generalize (g (r,true) ^^ g (r+ey,false)) = b
  cases a <;> cases b <;> norm_num [sg]

theorem pot_F (hL : 2 ≤ L) : potential L (fun g => ↑(nflux g)) = F L := by
  have he : (fun g : Gauge L => (nflux g : ℝ)) = ∑ r : Cell L, mismatch r := by
    funext g
    rw [Finset.sum_apply,nflux,negativeFaces]
    push_cast
    rfl
  rw [he,map_sum]
  exact Finset.sum_congr rfl fun r _ => pot_face hL r

theorem pot_code (hL : 2 ≤ L) {v : Gauge L → ℝ} (h : ∀ g, nflux g = 0 → v g = 0) :
    potential L v * code L = 0 := by
  let w (g : Gauge L) := v g / (nflux g : ℝ)
  have he : potential L v = potential L w * F L := by
    rw [← pot_F hL,pot_eq,pot_eq,pot_eq,← (loop_checks _).center_mul]
    apply congrArg (center _)
    funext g
    rw [← Complex.ofReal_mul]
    by_cases h₀ : nflux g = 0
    · simp [h₀,h _ h₀]
    exact congrArg Complex.ofReal (div_mul_cancel₀ _ (by exact_mod_cast h₀)).symm
  rw [he,mul_assoc,F_code,mul_zero]

end Potential
end Paths

end LoopEnergy

end Kitaev
