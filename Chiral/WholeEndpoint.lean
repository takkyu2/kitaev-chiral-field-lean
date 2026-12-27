module

public import Chiral.WholeLift
public import Chiral.StringCAR

/-!
# A cofinal family of transported tori with endpoint band states
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace BulkCAR
open Filter Topology WeakSpin SpinLimit PlaneSpin
open scoped MatrixOrder

variable {Q : Input} {b c : ℝ} {s r : ℕ} {T : Tower Q}
variable {A B : Stream T} {X Y : Expr}

open Continuation
variable {x y m M e : ℝ} {K : Triple} {U : Stream T} {d : ℕ → ℝ}

def Reaches (x y m : ℝ) (K : Triple) (d : ℕ → ℝ)
    (w : Reading Q) (V : Obs w.t.side) : Prop :=
  ∃ A, Follows (homotopy Q x y m K w.t.side) A d ∧ V = A 1 ∧
    homotopy Q x y m K w.t.side 1 = Q.H w.t.side

def Endpoint (x y m : ℝ) (K : Triple) (U : Stream T) (d : ℕ → ℝ) : Prop :=
  ∀ n, Reaches x y m K d (T.sample n) (U n)

theorem tower_of (hr : Claim.Road Q M x y m K) (hs : Claim.FiniteBand Q M e) :
    ∃ d : ℕ → ℝ, (∀ n, 0 ≤ d n) ∧ ∃ (T : Tower Q) (U : Stream T), Endpoint x y m K U d := by
  obtain ⟨_,_,_,_,d,hd,hw⟩ := hr
  obtain ⟨_,a,F,_,_,hb⟩ := hs
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hw.and hb)
  have ex (n : ℕ) : ∃ w : Reading Q, w.t.center = 0 ∧ n ≤ w.t.side ∧
      ∃ V, Reaches x y m K d w V := by
    let L := 2*(n+N+1)
    have : NeZero L := ⟨by unfold L; omega⟩
    have hl : Even L := even_two_mul _
    have hn := hN L (by unfold L; omega)
    have he := hn.1 hl
    have hc := (hn.2 hl).1
    obtain ⟨D,hD⟩ := hc.2.2.2.1
    obtain ⟨R,hR⟩ := (hc.2.2.2.2 D hD).2.2.1
    obtain ⟨A,hA⟩ := he.2.2.2.2.1
    have hg : 2 ≤ L := by unfold L; omega
    refine ⟨⟨⟨L,0,false⟩,rfl,hg,hl,D,R,hD,hR⟩,rfl,?_,A 1,A,hA,rfl,he.2.2.1⟩
    change n ≤ L
    unfold L
    omega
  choose w ho hn V hV using ex
  have hh : Tendsto (fun n => (w n).t.side) atTop atTop :=
    tendsto_atTop_mono hn tendsto_id
  exact ⟨d,hd,⟨w,ho,hh⟩,V,hV⟩

theorem Endpoint.carries (h : Endpoint x y m K U d) : Carries U d := by
  refine ⟨?_,?_,fun n => Effective.string_legs _⟩
  · intro n
    obtain ⟨A,hA,hU,_⟩ := h n
    rw [hU]
    exact (hA.2.2.1 1).1
  intro n
  obtain ⟨A,hA,hU,_⟩ := h n
  rw [hU]
  exact (hA.2.2.1 1).2.1

end BulkCAR
end Kitaev
