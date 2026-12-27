module

public import Chiral.LayerMatch
public import Chiral.BudgetMove
public import Chiral.BudgetRest

/-!
# Exact equivalence modulo scalar shifts and the data passed between scales
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Iteration
open Majorana FluxBound Paths Matter Shell Soft Frequency
open scoped MatrixOrder

open Scale
variable {L : ℕ} [NeZero L] {p : Cell L} {m n j l N B M : ℕ}
variable {H A D U Z : Obs L} {d : Chart H} {X Y P Q V W R T : Cell L → Obs L}
variable {F G : Frame (Space L)} {a b c e f g t u v w x y z r s : ℝ}

def Related (A H : Obs L) : Prop :=
  ∃ U : Obs L, U ∈ unitary (Obs L) ∧ ∃ z : ℂ, star z = z ∧ dress U A = H + z • (1:Obs L)

theorem Related.refl (A : Obs L) : Related A A :=
  ⟨1,Submonoid.one_mem _,0,star_zero _,by simp [dress]⟩

theorem Related.trans (h : Related A H) (k : Related H D) : Related A D := by
  obtain ⟨U,hu,z,hz,he⟩ := h
  obtain ⟨V,hv,w,hw,hf⟩ := k
  refine ⟨V*U,Submonoid.mul_mem _ hv hu,w+z,by rw [star_add,hz,hw],?_⟩
  have hh : dress (V*U) A = dress V (dress U A) := by simp only [dress,star_mul,mul_assoc]
  rw [hh,he,dress_add,dress_smul,dress_one hv,hf,add_smul,add_assoc]

theorem Related.flow (hu : star U = -U) {k : ℂ} (hk : star k = k)
    (he : Frequency.flow U 1 A = H+k • (1:Obs L)) : Related A H := by
  rw [flow_dress hu] at he
  exact ⟨_,star_unit (exp_unit hu _),_,hk,he⟩

theorem Protected.weaken (h : Protected H D e a) (hb : a ≤ b) : Protected H D e b :=
  {h with bound := h.bound.mono (smul_le_smul_of_nonneg_right hb (first_lower h.herm))}

structure Running (A : Obs L) (d : Chart H) (V : Cell L → Obs L)
    (n : ℕ) (e u v w y a : ℝ) (D : Obs L) (X P : Cell L → Obs L) : Prop where
  rel : Related A (H+D+∑ p, (X p+P p))
  keep : Protected H D (2*e) a
  lead : ∀ p, Carries d (E H 1+e/2) (V p) (X p)
  herm : ∀ p, (X p + P p).IsHermitian
  rest : ∀ p, (P p).IsHermitian
  total : ∀ p, Envelope p n (X p + P p) w v
  tail : ∀ p, Envelope p n (P p) y v
  start : Timed H n u e
  cone : Timed (H+D) n u e

def Reached (A : Obs L) (d : Chart H) (V : Cell L → Obs L)
    (n : ℕ) (e u v w y a : ℝ) : Prop :=
  ∃ D X P, Running A d V n e u v w y a D X P

theorem Running.nn (h : Running A d V n e u v w y a D X P) : 0 ≤ w := (h.total 0).nn

theorem Running.rest_nn (h : Running A d V n e u v w y a D X P) : 0 ≤ y := (h.tail 0).nn

end Iteration
end Kitaev
