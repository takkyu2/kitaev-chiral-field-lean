module

public import Chiral.Holonomy
public import Chiral.Microscopic

/-!
# Two physical strings that independently flip the torus holonomies
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Paths
variable {L : ℕ} [NeZero L]

def stripeRot (a : Axis) (m : Site L → Bit) :=
  word (sites L) fun i => if m i = 1 then σ i a else 1

theorem rot_unit (a : Axis) (m : Site L → Bit) : stripeRot a m ∈ unitary (Obs L) := by
  apply word_unitary
  intro i _
  split
  · exact (σ_reflection _ _).unit
  exact (unitary _).one_mem

theorem stripe_rotates (a : Axis) (m : Site L → Bit) (i : Site L) (b : Axis) :
    Cross (stripeRot a m) (σ i b) (m i * (1+δ b a)) := by
  have h (j : Site L) : Cross (σ i b) (if m j = 1 then σ j a else 1)
      (δ i j * (m j * (1+δ b a))) := by
    rcases (show ∀ c : Bit, c = 0 ∨ c = 1 by decide) (m j) with he|he
    · simp [he]
    simpa [he] using σ_cross i j b a
  have hh := cross_word (f := fun j => if m j = 1 then σ j a else 1)
    (sites L) _ (fun j _ => h j)
  rw [sites,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset] at hh
  apply Cross.symm
  simpa [stripeRot,sites,δ,ite_mul] using hh

def dualLine (r : Cell L) (b : Bool) : Bit :=
  if b then δ r.2 0 else δ r.1 0

def dualEdge (r : Cell L) (b a : Bool) := δ b a * dualLine r b

def dualBits (hl : Even L) (b a : Bool) (i : Site L) : Bit :=
  if a = b then (if i.2 then 0 else dualLine i.1 b)
  else dualLine i.1 b * ((if b then cx hl i.1 else cy hl i.1) + (if i.2 then 0 else 1))

def dual (hl : Even L) (b : Bool) :=
  stripeRot 1 (dualBits hl b false) * stripeRot 0 (dualBits hl b true)

theorem dual_unit (hl : Even L) (b : Bool) : dual hl b ∈ unitary (Obs L) :=
  (unitary _).mul_mem (rot_unit _ _) (rot_unit _ _)

theorem dual_axis (hl : Even L) (b a : Bool) (i : Site L) :
    Cross (dual hl b) (σ i (axis a)) (dualBits hl b a i) := by
  have hh := (stripe_rotates 1 (dualBits hl b false) i (axis a)).mul_left
    (stripe_rotates 0 (dualBits hl b true) i (axis a))
  cases a <;> simpa [dual,axis,δ] using hh

theorem dual_z (hl : Even L) (b : Bool) (i : Site L) :
    Cross (dual hl b) (σ i 2) (dualBits hl b false i + dualBits hl b true i) := by
  simpa [dual,δ] using (stripe_rotates 1 (dualBits hl b false) i 2).mul_left
    (stripe_rotates 0 (dualBits hl b true) i 2)

theorem dual_dimer (hl : Even L) (b : Bool) (r : Cell L) :
    Commute (dual hl b) (az r) := by
  have hh := (dual_z hl b (r,false)).mul_right (dual_z hl b (r,true))
  have he (x y : Bit) : x + (x*(y+1)) + x*y = 0 := by decide +revert
  cases b <;> simpa [dualBits,az,sa,sb,he,add_comm] using hh

theorem dual_link (hl : Even L) (b a : Bool) (r : Cell L) :
    Cross (dual hl b) (link r a) (dualEdge r b a) := by
  apply Cross.mul_right_comm _ (dual_dimer _ _ _)
  have hh := (dual_axis hl b a (r,false)).mul_right (dual_axis hl b a (r+step a,true))
  have he : dualBits hl b a (r,false) + dualBits hl b a (r+step a,true) = dualEdge r b a := by
    cases a <;> cases b <;> simp [dualBits,dualEdge,dualLine,δ,cx,cy,step,ex,ey,-ZMod.castHom_apply]
  rw [he] at hh
  exact hh

theorem dual_face (hL : 2 ≤ L) (hl : Even L) (b : Bool) (r : Cell L) :
    Commute (dual hl b) (W r) := by
  have hh := ((dual_link hl b false r).mul_right (dual_link hl b true (r+ex))).mul_right
    ((dual_link hl b true r).mul_right (dual_link hl b false (r+ey)))
  have he : dualEdge r b false + dualEdge (r+ex) b true +
      (dualEdge r b true + dualEdge (r+ey) b false) = 0 := by
    cases b <;> simp [dualEdge,dualLine,δ,ex,ey]
  have hs := (yx_path r).adjoint
  rw [← plaquette hL,hs]
  rw [he,cross_zero] at hh
  rw [Matrix.mul_smul]
  exact hh.smul_right _

theorem dual_code (hL : 2 ≤ L) (hl : Even L) (b : Bool) :
    Commute (dual hl b) (code L) := by
  rw [code_factor]
  exact (vacuum_commute fun r _ => dual_dimer hl b r).mul_right
    (vacuum_commute fun r _ => dual_face hL hl b r)

def lineOp (L : ℕ) [NeZero L] (a : Bool) (n : ℕ) :=
  word (List.range n) fun t => link (lineCell L a t) a

theorem line_dual (hl : Even L) (a b : Bool) :
    Cross (dual hl b) (lineOp L a L) (δ b a) := by
  have hh := cross_word (List.range L) (fun t => dualEdge (lineCell L a t) b a)
    (fun t _ => dual_link hl b a (lineCell L a t))
  have he : ((List.range L).map (fun t => dualEdge (lineCell L a t) b a)).sum = δ b a := by
    rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,
      Finset.sum_eq_single 0]
    · cases a <;> cases b <;> simp [dualEdge,dualLine,lineCell,δ]
    · intro t ht hn
      have hz : (t:ZMod L) ≠ 0 := by
        intro h
        apply hn
        simpa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ht)] using congrArg ZMod.val h
      cases a <;> cases b <;> simp [dualEdge,dualLine,lineCell,δ,hz]
    · simp [NeZero.pos L]
  rw [he] at hh
  exact hh

theorem line_zero (hL : 2 ≤ L) (hl : Even L) (a : Bool) :
    trace (code L * lineOp L a L) = 0 := by
  apply word_unitary_trace (dual_unit hl a)
  exact Cross.comm_mul_right (dual_code hL hl a) (by simpa only [δ_self] using line_dual hl a a)

theorem lines_zero (hL : 2 ≤ L) (hl : Even L) :
    trace (code L * (lineOp L false L * lineOp L true L)) = 0 := by
  apply word_unitary_trace (dual_unit hl false)
  apply Cross.comm_mul_right (dual_code hL hl _)
  simpa only [show δ false false + δ false true = 1 by decide] using
    (line_dual hl false false).mul_right (line_dual hl true false)

end Paths
end Kitaev
