module

public import Chiral.WholeTori
public import Chiral.WholeCliffordState

/-!
# The common periodic spin state contains the exact integer-labelled string algebra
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

open Continuation Bloch
variable {x y m M e : ℝ} {K : Triple} {U : Stream T} {d : ℕ → ℝ}

theorem spinCAR (hr : Claim.Road Q M x y m K) (hs : Claim.FiniteBand Q M e)
    (hw : FullWick Q x y m K) : SpinCAR Q x y m K := by
  obtain ⟨d,hd,T,U,hu⟩ := tower_of hr hs
  refine ⟨d,hd,?_⟩
  intro E _ _ _ π Ω h
  have hf := display h T
  have hc := hu.carries
  obtain ⟨D,hD,hskew,hl,hv⟩ := hc.lift hf
  have hW (l : List Label) : inner ℂ Ω (evenWord D l Ω) =
      QuasiFree.wick (pairing (occupied x y m)) l := by
    have hh := (realize_word hf (fun i => unit_control (hc.leg_unit i)) hv l).2
    exact tendsto_nhds_unique (hh.expect (measured h T) h.1) (hu.expect hw l)
  exact ⟨D,hD,hskew,hl,from_tori hu hv,clifford_of hD hskew hW,hW⟩

end BulkCAR
end Kitaev
