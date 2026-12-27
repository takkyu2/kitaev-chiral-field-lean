module

public import Chiral.Legs
public import Chiral.Splitting

/-!
# Holonomies and a globally twisted grid for every flat sign field
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Paths
open Patch FluxBound Matter Grid
variable {L : ℕ} [NeZero L]

def wind (g : Gauge L) (b : Bool) :=
  ∏ t ∈ Finset.range L, sg (g (lineCell L b t,b))

def periodic (g : Gauge L) : Prop := wind g false = 1 ∧ wind g true = 1

omit [NeZero L] in
theorem wind_sq (g : Gauge L) (b : Bool) : wind g b ^ 2 = 1 := by
  rw [wind,sq,← Finset.prod_mul_distrib]
  simp [sg_mul,show sg false = 1 by rfl]

omit [NeZero L] in
theorem wind_sign (g : Gauge L) (b : Bool) : wind g b = 1 ∨ wind g b = -1 :=
  sq_eq_one_iff.mp (wind_sq g b)

/-- Put the potential level crossing at index zero of the periodic grid. -/
def twist (g : Gauge L) (b : Bool) :=
  if wind g b = 1 then (-1:ℂ) else Complex.exp (Real.pi * Complex.I / (L:ℂ))

theorem twist_pow (hl : Even L) (g : Gauge L) (b : Bool) :
    twist g b ^ L = wind g b := by
  unfold twist
  split
  next h => rw [hl.neg_one_pow,h]
  next h =>
    rw [← Complex.exp_nat_mul,mul_div_cancel₀ _ (by exact_mod_cast (NeZero.ne L)),
      Complex.exp_pi_mul_I,(wind_sign g b).resolve_left h]

omit [NeZero L] in
theorem twist_norm (g : Gauge L) (b : Bool) :
    ‖twist g b‖ = 1 := by
  have h : (L:ℂ) = (↑(L:ℝ) : ℂ) := by simp
  unfold twist
  split
  · simp
  rw [h,Complex.norm_exp]
  simp [Complex.div_re]

def eigenphase (g : Gauge L) (b : Bool) (i : ZMod L) := twist g b * root i

theorem eigenphase_unit (g : Gauge L) (b : Bool) (i : ZMod L) :
    ‖eigenphase g b i‖ = 1 := by simp [eigenphase,twist_norm]

theorem eigenphase_cross (hl : Even L) (g : Gauge L) (b : Bool) (i : ZMod L) :
    eigenphase g b i = -1 ↔ wind g b = 1 ∧ i = 0 := by
  constructor
  · intro he
    have hu := congrArg (· ^ L) he
    simp only [eigenphase,mul_pow,twist_pow hl,root_pow,ZMod.natCast_self,zero_mul,root_zero,
      mul_one,hl.neg_one_pow] at hu
    refine ⟨hu,ZMod.injective_stdAddChar ?_⟩
    change root i = root 0
    simpa [eigenphase,twist,hu] using he
  rintro ⟨h,rfl⟩
  simp [eigenphase,twist,h]

def route (g : Gauge L) (b : Bool) (r : Cell L) := twist g b * sg (g (r,b))
def gaugePhase (g : Gauge L) (r : Cell L) :=
  path (route g false) (route g true) 0 r.1.val r.2.val

omit [NeZero L] in
theorem route_unit (g : Gauge L) (b : Bool) : UnitField (route g b) := by
  intro r
  rw [route,norm_mul,twist_norm]
  cases g (r,b) <;> simp [sg]

omit [NeZero L] in
theorem gauge_unit (g : Gauge L) : UnitField (gaugePhase g) :=
  fun _ => path_unit (route_unit _ _) (route_unit _ _) _ _ _

theorem route_closed (hl : Even L) (g : Gauge L) (b : Bool) :
    ∏ t ∈ Finset.range L, route g b (lineCell L b t) = 1 := by
  simp only [route,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,twist_pow hl]
  exact (sq (wind g b)).symm.trans (wind_sq g b)

theorem route_clear {g : Gauge L} (hg : nflux g = 0) :
    Clear (route g false) (route g true) 0 L := by
  have hf : Flat (fun i => g (i,false)) (fun i => g (i,true)) := (flat_iff _ _).mpr hg
  intro i j _ _
  have hh := hf (place 0 i j)
  simp only [bad,ite_eq_left_iff,one_ne_zero,imp_false,not_not] at hh
  rw [FlatAt,route,route,route,route,mul_mul_mul_comm,sg_mul,hh,
    mul_mul_mul_comm (twist g true),sg_mul,mul_comm (twist g false)]

theorem roll (f : ℕ → ℂ) (h : f L = f 0) (z : ZMod L) :
    f (z+1).val = f (z.val+1) := by
  have hz : z + 1 = ((z.val+1 : ℕ) : ZMod L) := by simp
  rw [hz]
  rcases (Nat.succ_le_of_lt (ZMod.val_lt z)).eq_or_lt with he|he
  · change z.val+1 = L at he
    rw [he,ZMod.natCast_self,ZMod.val_zero,h]
  rw [ZMod.val_natCast_of_lt he]

theorem close_h (hl : Even L) (g : Gauge L) (j : ℕ) :
    path (route g false) (route g true) 0 L j =
    path (route g false) (route g true) 0 0 j := by
  have hh := route_closed hl g false
  simp only [lineCell,Bool.false_eq_true,ite_false] at hh
  simp [path,place,hh]

theorem close_v (hl : Even L) {g : Gauge L} (hg : nflux g = 0) {i : ℕ} (hi : i ≤ L) :
    path (route g false) (route g true) 0 i L =
    path (route g false) (route g true) 0 i 0 := by
  induction i with
  | zero =>
    have hh := route_closed hl g true
    simp only [lineCell,ite_true] at hh
    simp [path,place,hh]
  | succ i ih =>
    rw [path_h (route_clear hg) hi le_rfl,path_h (route_clear hg) hi (Nat.zero_le _),ih (by omega)]
    simp [place]

theorem gauge_step (hl : Even L) {g : Gauge L} (hg : nflux g = 0)
    (r : Cell L) (b : Bool) :
    gaugePhase g (r+step b) = gaugePhase g r * route g b r := by
  rcases r with ⟨i,j⟩
  have he : place (0 : Cell L) i.val j.val = (i,j) := by simp [place]
  cases b
  · change path (route g false) (route g true) 0 (i+1).val (j+0).val = _
    rw [add_zero,roll (fun n => path _ _ _ n j.val) (close_h hl g j.val),
      path_h (route_clear hg) (ZMod.val_lt i) (ZMod.val_lt j).le,he]
    rfl
  · change path (route g false) (route g true) 0 (i+0).val (j+1).val = _
    rw [add_zero,roll (path _ _ _ i.val) (close_v hl hg (ZMod.val_lt i).le),
      path_v,he]
    rfl

def orbital (g : Gauge L) := diagonal (gaugePhase g) * Grid.basis L

theorem orbital_unit (g : Gauge L) : orbital g ∈ unitary (Op (Cell L)) :=
  (unitary _).mul_mem (diag_unit (gauge_unit _)) basis_unit

theorem gauge_translate (hl : Even L) {g : Gauge L} (hg : nflux g = 0) (b : Bool) :
    shift L b g = dress (diagonal (gaugePhase g)) (translate (step b) (twist g b)) := by
  have h : shift L b g * diagonal (gaugePhase g) =
      diagonal (gaugePhase g) * translate (step b) (twist g b) := by
    ext i j
    rw [shift,mul_diagonal,diagonal_mul,Matter.translate,Matrix.smul_apply,
      smul_eq_mul,shift_entry,shift_entry]
    split
    next he =>
      rw [he,gauge_step hl hg,route]
      cases g (i,b) <;> simp [sg]
    simp
  rw [dress,← h,mul_assoc,(diag_unit (gauge_unit _)).2,mul_one]

theorem orbital_x (hl : Even L) {g : Gauge L} (hg : nflux g = 0) :
    shift L false g = dress (orbital g) (diagonal fun i => eigenphase g false i.1) := by
  rw [gauge_translate hl hg,translate_basis,orbital,dress_chain]
  simp [step,wave,ex,eigenphase]

theorem orbital_y (hl : Even L) {g : Gauge L} (hg : nflux g = 0) :
    shift L true g = dress (orbital g) (diagonal fun i => eigenphase g true i.2) := by
  rw [gauge_translate hl hg,translate_basis,orbital,dress_chain]
  simp [step,wave,ey,eigenphase]

end Paths
end Kitaev
