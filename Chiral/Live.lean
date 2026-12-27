module

public import Chiral.Winding

/-!
# Uniqueness of an active spin sector with prescribed boundary signs
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Paths
open FluxBound
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {g k : Gauge L}

def Live (g : Gauge L) := trace (code L * sector g) ≠ 0

def weight (b c : Bool) (g : Gauge L) :=
  if wind g false = sg b ∧ wind g true = sg c then (code L * sector g).rank else 0

theorem weight_sum (hL : 2 ≤ L) (hl : Even L) (b c : Bool) :
    (∑ g : Gauge L, weight b c g) = 1 := by
  have ht (g : Gauge L) : trace (code L * sector g) = ((code L * sector g).rank : ℂ) := by
    have hp := (code_proj _).mul (sector_proj g) (code_comm_sector hL g)
    exact trace_projector hp.isSelfAdjoint hp.isIdempotentElem.eq
  have he := boundary_trace hL hl b c
  simp_rw [ht] at he
  apply Nat.cast_injective (R := ℂ)
  simpa only [Nat.cast_sum,weight,Nat.cast_ite,Nat.cast_zero,Nat.cast_one] using he

omit [NeZero L] in
theorem wind_pair (g : Gauge L) : ∃ b c, wind g false = sg b ∧ wind g true = sg c := by
  have he (a) : ∃ b, wind g a = sg b := by
    rcases wind_sign g a with h|h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  obtain ⟨b,hb⟩ := he false
  obtain ⟨c,hc⟩ := he true
  exact ⟨_,_,hb,hc⟩

theorem Live.sector_ne (h : Live g) : sector g ≠ 0 := by
  intro he
  exact h (by rw [he,mul_zero,trace_zero])

theorem Live.rank (h : Live g) (hL : 2 ≤ L) (hl : Even L) : (code L * sector g).rank = 1 := by
  obtain ⟨b,c,hb⟩ := wind_pair g
  have hh := Finset.single_le_sum (f := weight b c) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ g)
  rw [weight_sum hL hl,weight,ite_eq_left hb] at hh
  have hp := (code_proj _).mul (sector_proj g) (code_comm_sector hL g)
  have hn : (code L * sector g).rank ≠ 0 := by
    intro he
    exact h (by rw [trace_projector hp.isSelfAdjoint hp.isIdempotentElem.eq,he,Nat.cast_zero])
  omega

theorem Live.trace_one (h : Live g) (hL : 2 ≤ L) (hl : Even L) :
    trace (code L * sector g) = 1 := by
  have hp := (code_proj _).mul (sector_proj g) (code_comm_sector hL g)
  rw [trace_projector hp.isSelfAdjoint hp.isIdempotentElem.eq,h.rank hL hl,Nat.cast_one]

theorem Live.unique (h : Live g) (hL : 2 ≤ L) (hl : Even L) (hk : Live k)
    (hw : ∀ a, wind g a = wind k a) : g = k := by
  classical
  by_contra hn
  obtain ⟨b,c,hb⟩ := wind_pair g
  have hc : wind k false = sg b ∧ wind k true = sg c := by simp only [← hw,hb, and_self]
  have hh : ∑ u ∈ ({g,k} : Finset (Gauge L)), weight b c u ≤
      ∑ u : Gauge L, weight b c u :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hn,weight_sum hL hl,weight,weight,ite_eq_left hb,ite_eq_left hc,
    h.rank hL hl,hk.rank hL hl] at hh
  omega

end Paths
end Kitaev
