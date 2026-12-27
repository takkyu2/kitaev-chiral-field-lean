module

public import Chiral.Outside

/-!
# Displacing and combining the two physical boundary twists
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Paths
variable {L : ℕ} [NeZero L] {i : Site L} {r : ℕ} {X : Obs L} {p q : Cell L}

def cutBits (hl : Even L) (p : Cell L) (b a : Bool) (j : Site L) :=
  dualBits hl b a (j.1-p,j.2)

def cut (hl : Even L) (p : Cell L) (b : Bool) :=
  stripeRot 1 (cutBits hl p b false) * stripeRot 0 (cutBits hl p b true)

theorem cut_unit (hl : Even L) (p : Cell L) (b : Bool) : cut hl p b ∈ unitary (Obs L) :=
  (unitary _).mul_mem (rot_unit _ _) (rot_unit _ _)

theorem cut_axis (hl : Even L) (p : Cell L) (b a : Bool) (i : Site L) :
    Cross (cut hl p b) (σ i (axis a)) (cutBits hl p b a i) := by
  have hh := (stripe_rotates 1 (cutBits hl p b false) i (axis a)).mul_left
    (stripe_rotates 0 (cutBits hl p b true) i (axis a))
  cases a <;> simpa [cut,axis,δ] using hh

theorem cut_z (hl : Even L) (p : Cell L) (b : Bool) (i : Site L) :
    Cross (cut hl p b) (σ i 2) (cutBits hl p b false i + cutBits hl p b true i) := by
  simpa [cut,δ] using (stripe_rotates 1 (cutBits hl p b false) i 2).mul_left
    (stripe_rotates 0 (cutBits hl p b true) i 2)

theorem cut_dimer (hl : Even L) (p : Cell L) (b : Bool) (r : Cell L) :
    Commute (cut hl p b) (az r) := by
  have hh := (cut_z hl p b (r,false)).mul_right (cut_z hl p b (r,true))
  have he (x y : Bit) : x + (x*(y+1)) + x*y = 0 := by decide +revert
  cases b <;> simpa [cutBits,dualBits,az,sa,sb,he,add_comm] using hh

theorem cut_link (hl : Even L) (p : Cell L) (b a : Bool) (r : Cell L) :
    Cross (cut hl p b) (link r a) (dualEdge (r-p) b a) := by
  apply Cross.mul_right_comm _ (cut_dimer _ _ _ _)
  have hh := (cut_axis hl p b a (r,false)).mul_right (cut_axis hl p b a (r+step a,true))
  have he : cutBits hl p b a (r,false) + cutBits hl p b a (r+step a,true) = dualEdge (r-p) b a := by
    simp only [cutBits,add_sub_right_comm]
    cases a <;> cases b <;> simp [dualBits,dualEdge,dualLine,δ,cx,cy,step,ex,ey,-ZMod.castHom_apply]
  rw [he] at hh
  exact hh

theorem cut_face (hL : 2 ≤ L) (hl : Even L) (p : Cell L) (b : Bool) (r : Cell L) :
    Commute (cut hl p b) (W r) := by
  have hh := ((cut_link hl p b false r).mul_right (cut_link hl p b true (r+ex))).mul_right
    ((cut_link hl p b true r).mul_right (cut_link hl p b false (r+ey)))
  have he : dualEdge (r-p) b false + dualEdge (r+ex-p) b true +
      (dualEdge (r-p) b true + dualEdge (r+ey-p) b false) = 0 := by
    cases b <;> simp [dualEdge,dualLine,δ,ex,ey]
  have hs := (yx_path r).adjoint
  rw [← plaquette hL,hs]
  rw [he,cross_zero] at hh
  rw [Matrix.mul_smul]
  exact hh.smul_right _

theorem cut_code (hL : 2 ≤ L) (hl : Even L) (p : Cell L) (b : Bool) :
    Commute (cut hl p b) (code L) := by
  rw [code_factor]
  exact (vacuum_commute fun r _ => cut_dimer hl p b r).mul_right
    (vacuum_commute fun r _ => cut_face hL hl p b r)

omit [NeZero L] in
theorem line_clear (hp : Corner i r p) (hq : rad i.1 q ≤ r) (b : Bool) :
    dualLine (q-p) b = 0 := by
  have hx : q.1 ≠ p.1 := by
    intro he
    have ht := le_trans (le_max_left _ _) hq
    rw [he] at ht
    exact hp.1.not_ge ht
  have hy : q.2 ≠ p.2 := by
    intro he
    have ht := le_trans (le_max_right _ _) hq
    rw [he] at ht
    exact hp.2.not_ge ht
  cases b <;> simp [dualLine,δ,sub_eq_zero,hx,hy]

theorem cut_local (hl : Even L) (hp : Corner i r p) (h : Local i r X) (b : Bool) :
    Commute X (cut hl p b) := by
  have hh (a : Bool) (j : Site L) (e : Axis) :
      Commute X (if cutBits hl p b a j = 1 then σ j e else 1) := by
    by_cases ht : r < rad i.1 j.1
    · split
      · exact h j ht e
      exact Commute.one_right _
    simp [cutBits,dualBits,line_clear hp (le_of_not_gt ht)]
  exact (word_commute fun j _ => hh false j 1).mul_right (word_commute fun j _ => hh true j 0)

def coord (a : Bool) (q : Cell L) := if a then q.2 else q.1

theorem cut_sum (p q : Cell L) (a b : Bool) :
    ((List.range L).map (fun t => dualEdge (q+lineCell L a t-p) b a)).sum = δ b a := by
  let v := coord a (p-q)
  by_cases hb : b = a
  · subst b
    have he (t : ℕ) : dualEdge (q+lineCell L a t-p) a a = δ (t:ZMod L) v := by
      cases a <;> simp [dualEdge,dualLine,lineCell,δ,v,coord,sub_eq_zero,eq_sub_iff_add_eq']
    simp_rw [he]
    rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,
      Finset.sum_eq_single v.val]
    · simp
    · intro t ht hn
      have hz : (t:ZMod L) ≠ v := by
        intro h
        apply hn
        simpa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ht)] using congrArg ZMod.val h
      simp [δ,hz]
    simp [ZMod.val_lt]
  simp [dualEdge,δ,hb]

theorem cut_around (hl : Even L) (p q : Cell L) (a b : Bool) :
    Cross (cut hl p b) (around q a L) (δ b a) := by
  have hh := cross_word (List.range L) (fun t => dualEdge (q+lineCell L a t-p) b a)
    (fun t _ => cut_link hl p b a (q+lineCell L a t))
  rw [cut_sum] at hh
  exact hh

theorem local_around (h : Local i r X) (hp : Corner i r p) (a : Bool) : Commute X (around p a L) := by
  have hh (n : ℕ) : r < rad i.1 (p + lineCell L a n) := by
    cases a
    · simp [rad,lineCell,hp.2]
    simp [rad,lineCell,hp.1]
  apply word_commute
  intro n _
  apply Commute.symm
  apply local_link h a (hh n)
  simpa only [line_succ,← add_assoc] using hh (n+1)

end Paths
end Kitaev
