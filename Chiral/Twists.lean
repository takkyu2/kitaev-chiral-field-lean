module

public import Chiral.Seam

/-!
# A physical spin rotation realizing any prescribed pair of boundary signs
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Paths
open FluxBound

variable {L : ℕ} [NeZero L] {i : Site L} {r : ℕ} {X T : Obs L} {p : Cell L}

structure TwistAt (p : Cell L) (m : Bool → Bit) (T : Obs L) : Prop where
  unit : T ∈ unitary (Obs L)
  dimers : ∀ u, Commute T (az u)
  keep : Commute T (code L)
  edges : ∀ u a, Cross T (link u a) (m a * dualLine (u-p) a)
  flips : ∀ q a, Cross T (around q a L) (m a)

def halfTwist (hl : Even L) (p : Cell L) (a : Bool) (m : Bool → Bit) :=
  if m a = 1 then cut hl p a else 1

def seam (hl : Even L) (p : Cell L) (m : Bool → Bit) :=
  halfTwist hl p false m * halfTwist hl p true m

theorem seam_spec (hL : 2 ≤ L) (hl : Even L) (p : Cell L) (m : Bool → Bit) :
    TwistAt p m (seam hl p m) := by
  have hu (a) : halfTwist hl p a m ∈ unitary (Obs L) := by
    rw [halfTwist]; split
    · exact cut_unit _ _ _
    exact (unitary _).one_mem
  have hd (a u) : Commute (halfTwist hl p a m) (az u) := by
    rw [halfTwist]; split
    · exact cut_dimer _ _ _ _
    exact Commute.one_left _
  have hc (a) : Commute (halfTwist hl p a m) (code L) := by
    rw [halfTwist]; split
    · exact cut_code hL _ _ _
    exact Commute.one_left _
  have he (b u a) : Cross (halfTwist hl p b m) (link u a) (m b * dualEdge (u-p) b a) := by
    rcases (show ∀ c : Bit, c = 0 ∨ c = 1 by decide) (m b) with hb|hb
    · simp [halfTwist,hb]
    simpa [halfTwist,hb] using cut_link hl p b a u
  have ha (b q a) : Cross (halfTwist hl p b m) (around q a L) (m b * δ b a) := by
    rcases (show ∀ c : Bit, c = 0 ∨ c = 1 by decide) (m b) with hb|hb
    · simp [halfTwist,hb]
    simpa [halfTwist,hb] using cut_around hl p q a b
  refine ⟨(unitary _).mul_mem (hu false) (hu true),fun u => (hd false u).mul_left (hd true u),
    (hc false).mul_left (hc true),?_,?_⟩
  · intro u a
    have ht := (he false u a).mul_left (he true u a)
    cases a <;> simpa [seam,dualEdge,δ] using ht
  intro q a
  have ht := (ha false q a).mul_left (ha true q a)
  cases a <;> simpa [seam,δ] using ht

theorem seam_local (hl : Even L) (hp : Corner i r p) (h : Local i r X) (m : Bool → Bit) :
    Commute X (seam hl p m) := by
  have ht (a) : Commute X (halfTwist hl p a m) := by
    rw [halfTwist]; split
    · exact cut_local _ hp h _
    exact Commute.one_right _
  exact (ht false).mul_right (ht true)

variable {m : Bool → Bit}

theorem TwistAt.on_path (h : TwistAt p m T) {u v : Cell L} {A : Obs L} (ha : Path u v A) :
    ∃ e, Cross T A e := by
  induction ha with
  | refl => exact ⟨0, by simp⟩
  | single u a => exact ⟨_,h.edges u a⟩
  | join _ _ ih hk =>
    obtain ⟨e,he⟩ := ih
    obtain ⟨f,hf⟩ := hk
    exact ⟨_,he.mul_right hf⟩
  | rev _ ih => exact ih
  | neg _ ih =>
    obtain ⟨e,he⟩ := ih
    exact ⟨e,by simpa using he.smul_right (-1)⟩

def TwistAt.phase (h : TwistAt p m T) (u : Cell L) := (h.on_path (stem_path u)).choose

theorem TwistAt.on_stem (h : TwistAt p m T) (u : Cell L) :
    Cross T (stem u) (h.phase u) := (h.on_path (stem_path u)).choose_spec

theorem TwistAt.on_leg (h : TwistAt p m T) (u : Pin L) :
    Cross T (leg u) (h.phase (Patch.cell u)) := by
  cases u with
  | inl u => exact h.on_stem u
  | inr u => exact ((h.on_stem u).mul_right_comm (h.dimers u)).smul_right _

def TwistAt.delta (h : TwistAt p m T) (i : Site L) :=
  h.phase i.1 + m i.2 * dualLine (i.1-p) i.2 + h.phase (i.1+step i.2)

theorem TwistAt.on_loop (h : TwistAt p m T) (i : Site L) :
    Cross T (loopCheck i) (h.delta i) := by
  rw [loopCheck,loop,(stem_path _).adjoint]
  exact ((h.on_stem _).mul_right (h.edges _ _)).mul_right ((h.on_stem _).smul_right _)

theorem cross_dress {e : Bit} (ht : T ∈ unitary (Obs L)) (h : Cross T X e) :
    dress T X = sign₂ e • X := by
  rw [dress,h,Matrix.smul_mul,mul_assoc,ht.2,mul_one]

def TwistAt.change (h : TwistAt p m T) (g : Gauge L) : Gauge L :=
  fun i => g i ^^ decide (h.delta i = 1)

theorem TwistAt.changed (h : TwistAt p m T) (g : Gauge L) (i : Site L) :
    sg (h.change g i) = sg (g i) * sign₂ (h.delta i) := by
  rw [change,← sg_mul]
  rcases (show ∀ c : Bit, c = 0 ∨ c = 1 by decide) (h.delta i) with he|he <;> simp [he,sg]

theorem TwistAt.on_sector (h : TwistAt p m T) (g : Gauge L) :
    dress T (sector g) = sector (h.change g) := by
  suffices ∀ l, dress T (vacuum l (signed loopCheck g)) =
      vacuum l (signed loopCheck (h.change g)) from this _
  intro l
  induction l with
  | nil => exact dress_one h.unit
  | cons j l ih =>
    simp only [vacuum,word_cons] at ih ⊢
    rw [dress_mul h.unit,ih,accept,dress_smul,dress_add,dress_one h.unit,signed,dress_smul,
      cross_dress h.unit (h.on_loop j),accept,signed,h.changed,smul_smul]

end Paths
end Kitaev
