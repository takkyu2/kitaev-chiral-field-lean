module

public import Chiral.BallLimit

/-!
# Translation mixing and exponential clustering of plane spins
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Clustering
open Filter Topology PlaneSpin SpinLimit WeakSpin Claim BulkCAR Paths
open scoped MatrixOrder

variable {Q : Input} {M e a F : ℝ} {X Y : Expr} {p q : Tile}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {π : Expr → E →L[ℂ] E} {Ω : E}

theorem OnPlane.spins (h : OnPlane Q M a F π Ω) (i j : Strip) (b c : Axis) :
    ‖connectedPlane π Ω (.atom (i,b)) (.atom (j,c))‖ ≤
      localCost Q M F 0 0 * Real.exp (-(localRate Q M a * size (j.1-i.1))) := by
  obtain ⟨p,u⟩ := i
  obtain ⟨q,v⟩ := j
  have hh := h.2 (.atom ((0,u),b)) (.atom ((0,v),c)) p q
  simpa only [translate,planeBound,Expr.span,weight,size,Prod.fst_zero,Prod.snd_zero,
    Int.natAbs_zero,max_self,add_zero,Nat.sub_zero,mul_one] using hh

theorem OnPlane.at_infinity {ι : Type} {l : Filter ι} {p q : ι → Tile}
    (h : OnPlane Q M a F π Ω) (hr : 0 < localRate Q M a)
    (hd : Tendsto (fun i => size (q i-p i)) l atTop) (X Y : Expr) :
    Tendsto (fun i => expect π Ω ((translate (p i) X).mul (translate (q i) Y))) l
      (𝓝 (expect π Ω X * expect π Ω Y)) := by
  have ht : Tendsto (fun i => size (q i-p i) - (X.span+Y.span)) l atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [hd.eventually (eventually_ge_atTop (n + (X.span+Y.span)))] with i hi
    change n + (X.span+Y.span) ≤ size (q i-p i) at hi
    omega
  have ht' := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  have hd' := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (ht'.const_mul_atTop hr))
  have hb : Tendsto (fun i => planeBound Q M a F X Y (p i) (q i)) l (𝓝 0) := by
    simpa only [Function.comp_apply,planeBound,mul_zero,zero_mul] using
      (((hd'.const_mul (localCost Q M F X.span Y.span)).mul_const (weight X)).mul_const (weight Y))
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hb.eventually_lt_const hε] with i hi
  have hh := (h.2 X Y (p i) (q i)).trans_lt hi
  rw [connectedPlane,h.1,h.1] at hh
  rwa [dist_eq_norm]

end Clustering
end Kitaev
