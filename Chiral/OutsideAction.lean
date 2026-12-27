module

public import Chiral.ShellPrice

/-!
# Pauli rotations in the complement of a cell ball
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p q : Cell L} {s r : ℕ} {T U X : Obs L}

structure Away (p : Cell L) (r : ℕ) (T : Obs L) : Prop where
  unit : T ∈ unitary (Obs L)
  inside : ∀ X, Local (p,false) r X → Commute X T
  edges : ∀ q b, ∃ e, Cross T (link q b) e
  dimers : ∀ q, ∃ e, Cross T (az q) e

namespace Away

theorem one (p : Cell L) (r : ℕ) : Away p r 1 :=
  ⟨(unitary _).one_mem,fun _ _ => Commute.one_right _,
    fun _ _ => ⟨0,by simp⟩,fun _ => ⟨0,by simp⟩⟩

theorem mul (h : Away p r T) (k : Away p r U) : Away p r (T*U) := by
  refine ⟨(unitary _).mul_mem h.unit k.unit,fun X hX =>
    (h.inside X hX).mul_right (k.inside X hX),?_,?_⟩
  · intro q b
    obtain ⟨_,he⟩ := h.edges q b
    obtain ⟨_,hf⟩ := k.edges q b
    exact ⟨_,he.mul_left hf⟩
  intro q
  obtain ⟨_,he⟩ := h.dimers q
  obtain ⟨_,hf⟩ := k.dimers q
  exact ⟨_,he.mul_left hf⟩

theorem spin (hq : r < rad p q) (a : Axis) : Away p r (sa q a) where
  unit := σ_unitary _ _
  inside _X hx := hx (q,false) hq a
  edges v b := ⟨_,((sa_cross q v a (axis b)).mul_right_comm (sa_sb _ _ _ _)).mul_right
    ((sa_cross q (v+step b) a 2).mul_right_comm (sa_sb _ _ _ _))⟩
  dimers v := ⟨_,(sa_cross q v a 2).mul_right_comm (sa_sb _ _ _ _)⟩

theorem twist (hL : 2 ≤ L) (hl : Even L) (hq : Corner (p,false) r q) (m : Bool → Bit) :
    Away p r (seam hl q m) :=
  let h := seam_spec hL hl q m
  ⟨h.unit,fun _ hx => seam_local hl hq hx m,fun _ _ => ⟨_,h.edges _ _⟩,
    fun u => ⟨0,cross_zero.mpr (h.dimers u)⟩⟩

theorem path (h : Away p r T) {u v : Cell L} {A : Obs L} (ha : Path u v A) :
    ∃ e, Cross T A e := by
  induction ha with
  | refl => exact ⟨0,by simp⟩
  | single u a => exact h.edges u a
  | join _ _ ih hk =>
    obtain ⟨_,he⟩ := ih
    obtain ⟨_,hf⟩ := hk
    exact ⟨_,he.mul_right hf⟩
  | rev _ ih => exact ih
  | neg _ ih =>
    obtain ⟨e,he⟩ := ih
    exact ⟨e,by simpa using he.smul_right (-1)⟩

variable (h : Away p r T)

def phase (u : Cell L) := (h.path (stem_path u)).choose
def flip (u : Cell L) := (h.dimers u).choose
def edgeBit (u : Cell L) (a : Bool) := (h.edges u a).choose

theorem on_stem (u : Cell L) : Cross T (stem u) (h.phase u) := (h.path (stem_path u)).choose_spec

def parityAt (i : Pin L) := Sum.elim h.phase (fun q => h.phase q + h.flip q) i

theorem on_leg (u : Pin L) : Cross T (leg u) (h.parityAt u) := by
  cases u with
  | inl u => exact h.on_stem u
  | inr u => exact ((h.on_stem u).mul_right (h.dimers u).choose_spec).smul_right _

def delta (i : Site L) := h.phase i.1 + h.edgeBit i.1 i.2 + h.phase (i.1+step i.2)

theorem on_loop (i : Site L) : Cross T (loopCheck i) (h.delta i) := by
  rw [loopCheck,Paths.loop,(stem_path _).adjoint]
  exact ((h.on_stem _).mul_right (h.edges _ _).choose_spec).mul_right ((h.on_stem _).smul_right _)

def change (g : Gauge L) : Gauge L := fun i => g i ^^ decide (h.delta i = 1)

theorem changed (g : Gauge L) (i : Site L) :
    sg (h.change g i) = sg (g i) * sign₂ (h.delta i) := by
  rw [change,← sg_mul]
  rcases (show ∀ c : Bit, c = 0 ∨ c = 1 by decide) (h.delta i) with he|he <;> simp [he,sg]

theorem on_sector (g : Gauge L) : dress T (sector g) = sector (h.change g) := by
  suffices ∀ l, dress T (vacuum l (signed loopCheck g)) =
      vacuum l (signed loopCheck (h.change g)) from this _
  intro l
  induction l with
  | nil => exact dress_one h.unit
  | cons j l ih =>
    simp only [vacuum,word_cons] at ih ⊢
    rw [dress_mul h.unit,ih,accept,dress_smul,dress_add,dress_one h.unit,signed,dress_smul,
      cross_dress h.unit (h.on_loop j),accept,signed,h.changed,smul_smul]

end Away

end Shell
end Kitaev
