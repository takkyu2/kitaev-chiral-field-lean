module

public import Chiral.NodeSelection

/-!
# Change of marked cell and the corresponding Clifford frame
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p : Cell L} {r n m : ℕ}
variable {x y κ a b τ d u ε : ℝ} {z w : ℂ} {P Q X Y : Obs L}

variable {s : Sample x y} {t : View} {k : Gauge t.side} {i j : Strip} {o q : Tile}
variable {A B : Family} {l f h e : Bool}

abbrev View.slide (t : View) (q : Tile) : View := ⟨t.side,t.point q,t.flip⟩
def relocate (q : Tile) (A : Family) : Family := fun t => A (t.slide q)

abbrev Sample.slide (s : Sample x y) (q : Tile) : Sample x y :=
  ⟨s.t.slide q,s.even,s.big,s.k,s.flat,s.m,s.small,s.R,s.state,s.support,s.zero⟩

theorem slide_tendsto (x y : ℝ) (q : Tile) : Tendsto (fun s => Sample.slide s q)
    (plane x y) (plane x y) := by
  rw [tendsto_def]
  intro U hU
  obtain ⟨n,δ,hδ,h⟩ := plane_iff.mp hU
  exact plane_iff.mpr ⟨n,δ,hδ,fun s hs hu => h (s.slide q) hs hu⟩

theorem slide_large (q : Tile) : Tendsto (fun t => View.slide t q) large large := by
  unfold large
  exact tendsto_comap_iff.mpr tendsto_comap

theorem View.signed_add (t : View) (o q : Tile) : t.signed (o+q) = t.signed o+t.signed q := by
  unfold signed; split <;> simp [add_comm]

theorem View.slide_point (t : View) (o q : Tile) : (t.slide o).point q = t.point (o+q) := by
  rw [point_eq,point_eq]
  change t.point o+delta t.side (t.signed q) = _
  rw [point_eq,signed_add,delta_add,add_assoc]

theorem View.slide_site (t : View) (o q : Tile) (l : Bool) :
    (t.slide o).site (q,l) = t.site (o+q,l) := by
  rw [site,site,slide_point]

omit [NeZero L] in
theorem thread_chain (g : Gauge L) (p : Cell L) (o q : Tile) :
    thread g p o * thread g (p+delta L o) q = thread g p (o+q) := by
  have hu := norm_ne_zero_iff.mp ((Paths.gauge_unit g (p+delta L o)).trans_ne one_ne_zero)
  have ht (b : Bool) := norm_ne_zero_iff.mp ((Paths.twist_norm g b).trans_ne one_ne_zero)
  rw [thread,thread,thread,theta_add (ht _) (ht _),delta_add,add_assoc]
  have hv := norm_ne_zero_iff.mp ((Paths.gauge_unit g p).trans_ne one_ne_zero)
  have h₀ := ht false
  have h₁ := ht true
  unfold theta
  field_simp

theorem View.slide_align (t : View) (k : Gauge t.side) (o q : Tile) (l : Bool) :
    t.align k (o+q,l) = thread k t.center (t.signed o) * (t.slide o).align k (q,l) := by
  rw [align,align]
  change t.sign (q,l)*thread k t.center (t.signed (o+q)) =
    thread k t.center (t.signed o)*(t.sign (q,l)*thread k (t.point o) (t.signed q))
  rw [mul_left_comm (thread _ _ _),t.point_eq,thread_chain,t.signed_add]

theorem input_move (hL : 2 ≤ L) {p v : Cell L} (hv : rad p v + r < L/2)
    (hX : Local (v,false) r X) (g : Gauge L) :
    Soft.input g p X = Soft.input g v X := by
  have hd : r < rad v (far p) := by
    have ha : rad p v+r < rad p (far p) :=
      (far_corner hL hv (p,false)).1.trans_le (le_max_left _ _)
    have hb := rad_triangle p v (far p)
    omega
  have he := Paths.outside hX g (far_corner hL (by omega) (v,false)) (.inl (far p)) hd
  have hh := exterior_extend (legs L) _ _ he
  have ht := hh.eq
  change gamma leg (.inl (far p)) * Soft.input g v X =
    Soft.input g v X * gamma leg (.inl (far p)) at ht
  have hm := congrArg (fun A => A.toBlocks₂₁) ht
  simp only [gamma,Soft.input,extend_apply,fromBlocks_multiply,
    zero_mul,mul_zero,add_zero,zero_add] at hm
  change leg (.inl (far p)) * compressAt g X =
    dress (leg (.inl (far v))) (compressAt g X) * leg (.inl (far p)) at hm
  rw [Soft.input,Soft.input,extend_apply,extend_apply,dress,hm,mul_assoc,((legs L).unit _).2,mul_one]


theorem size_add (o q : Tile) : size (o+q) ≤ size o+size q := by
  have hv := Int.natAbs_add_le o.1 q.1
  have hw := Int.natAbs_add_le o.2 q.2
  simp only [size,Prod.fst_add,Prod.snd_add]
  omega

theorem slide_box (o : Tile) (h : size o+r ≤ n) (U : Tile → ℂ)
    (hu : ∀ q ∈ box n, r < size (q-o) → U q = 0) :
    (∑ q ∈ box n, U q) = ∑ q ∈ box r, U (o+q) := by
  have hi : Set.InjOn (o+·) ↑(box r) := fun _ _ _ _ => add_left_cancel
  rw [← Finset.sum_image hi]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro q hq
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
    exact (mem_box _).mpr ((size_add _ _).trans ((Nat.add_le_add_left ((mem_box _).mp hv) _).trans h))
  exact fun q hq hn => hu q hq (lt_of_not_ge fun he => hn (Finset.mem_image.mpr
    ⟨q-o,(mem_box _).mpr he,by abel⟩))

end PlaneSpin
end Kitaev
