module

public import Chiral.CroppedCentral

/-!
# Exterior spin orbits and the well-defined image of a stabilized corner
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell Matter Bloch
open scoped MatrixOrder

open scoped Kronecker
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {p q : Cell L} {g k : Gauge L}
variable {s r n m j l w : ℕ} {x y κ t u a b c ε : ℝ}
variable {X Y P R T : Obs L} {G B E : Op (Pin L)}

theorem spin_away {i : Site L} (hi : r < separation (p,false) i) (a : Axis) :
    Away p r (σ i a) where
  unit := σ_unitary _ _
  inside _ hx := hx i hi a
  edges q b := ⟨_,((σ_cross i (q,false) a (axis b)).mul_right
    (σ_cross i (q+step b,true) a (axis b))).mul_right
    ((σ_cross i (q+step b,false) a 2).mul_right (σ_cross i (q+step b,true) a 2))⟩
  dimers q := ⟨_,(σ_cross i (q,false) a 2).mul_right (σ_cross i (q,true) a 2)⟩

theorem cross_inv (ht : T ∈ unitary _) {e : Bit} (he : Cross T X e) : Cross (star T) X e := by
  have hh := congrArg (fun B => star T * B * star T)
    (show X*T = sign₂ e • (T*X) from he.symm)
  rwa [Matrix.mul_smul,Matrix.smul_mul,← mul_assoc (star T) T,ht.1,one_mul,mul_assoc,
    mul_assoc X T,ht.2,mul_one] at hh

theorem away_star (h : Away p r T) : Away p r (star T) := by
  refine ⟨star_unit h.unit,fun A ha => ?_,fun q a => ?_,fun q => ?_⟩
  · exact (cross_zero.mp (cross_inv h.unit (cross_zero.mpr (h.inside _ ha).symm))).symm
  · obtain ⟨e,he⟩ := h.edges q a
    exact ⟨e,cross_inv h.unit he⟩
  obtain ⟨e,he⟩ := h.dimers q
  exact ⟨e,cross_inv h.unit he⟩

def Reach (p : Cell L) (r : ℕ) (k g : Gauge L) :=
  ∃ U, Away p r U ∧ dress U (sector k) = sector g

open Classical in
def carry (p : Cell L) (r : ℕ) (k g : Gauge L) (X : Obs L) :=
  if h : Reach p r k g then dress h.choose X else 0

theorem stable_image (hn : sector k ≠ 0) (hy : Stable p r k X)
    {U V : Obs L} (hu : Away p r U) (hv : Away p r V)
    (he : dress U (sector k) = dress V (sector k)) :
    dress U X = dress V X := by
  have h := (away_star hv).mul hu
  have hh : h.change k = k := by
    apply sector_unique (h.ne hn)
    rw [← h.on_sector,dress_chain,he,dress_cancel' hv.unit]
  have hc : dress (star V*U) X = X := by
    rw [dress,(hy _ h hh).eq,mul_assoc,h.unit.2,mul_one]
  rw [dress_chain] at hc
  rw [← dress_cancel hv.unit (dress U X),hc]

theorem carry_eq (hn : sector k ≠ 0) (hy : Stable p r k X)
    (ht : Away p r T) (he : dress T (sector k) = sector g) : carry p r k g X = dress T X := by
  have hh : Reach p r k g := ⟨_,ht,he⟩
  rw [carry,dite_eq_left hh]
  exact stable_image hn hy hh.choose_spec.1 ht (hh.choose_spec.2.trans he.symm)

theorem carry_self (hn : sector k ≠ 0) (hy : Stable p r k X) : carry p r k k X = X := by
  rw [carry_eq hn hy (Away.one _ _) (by simp [dress])]
  simp [dress]

theorem carry_action (hn : sector k ≠ 0) (hy : Stable p r k X) (h : Away p r T)
    (g : Gauge L) : dress T (carry p r k g X) = carry p r k (h.change g) X := by
  by_cases hh : Reach p r k g
  · obtain ⟨U,hu,he⟩ := hh
    rw [carry_eq hn hy hu he,← dress_chain,carry_eq hn hy (h.mul hu) (by
      rw [dress_chain,he,h.on_sector])]
  have hf : ¬Reach p r k (h.change g) := by
    rintro ⟨U,hu,he⟩
    exact hh ⟨_,(away_star h).mul hu,by rw [dress_chain,he,← h.on_sector,dress_cancel' h.unit]⟩
  simp [carry,hh,hf,dress]

def changeEquiv (h : Away p r T) : Gauge L ≃ Gauge L where
  toFun := h.change
  invFun := h.change
  left_inv g := by funext i; simp [Away.change]
  right_inv g := by funext i; simp [Away.change]

def orbit (p : Cell L) (r : ℕ) (k : Gauge L) (X : Obs L) := ∑ g, carry p r k g X

theorem orbit_local (hn : sector k ≠ 0) (hy : Stable p r k X) :
    Local (p,false) r (orbit p r k X) := by
  intro i hi b
  have h := spin_away hi b
  apply Commute.symm
  apply dressed_comm h.unit
  have he : dress (σ i b) (orbit p r k X) = ∑ g, dress (σ i b) (carry p r k g X) := by
    simp only [dress,orbit,Finset.mul_sum,Finset.sum_mul]
  rw [he]
  exact Fintype.sum_equiv (changeEquiv h) _ _ (fun g => carry_action hn hy h g)

end Soft
end Kitaev
