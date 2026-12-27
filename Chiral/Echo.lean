module

public import Chiral.Twin

/-!
# Conjugate matrix elements tested on plane spin products
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency
open scoped MatrixOrder

open Topology
variable {x y u v C D : ℝ} {z w : ℂ} {m n : ℕ}

abbrev Family := (t : View) → Obs t.side
abbrev Probe (x y : ℝ) := (s : Sample x y) → Obs s.t.side →ₗ[ℂ] ℂ

def read (F : Probe x y) (A : Family) (s : Sample x y) := F s (A s.t)
def word (l : List Letter) : Family := fun t => t.op l
def mirror (l : List Letter) : Family := ((-1:ℂ)^l.length) • word l

def Light (F : Probe x y) := ∃ c : ℝ, 0 ≤ c ∧ ∀ s X, ‖F s X‖ ≤ c * ‖X‖
def Small (A : Family) := ∃ c : ℝ, 0 ≤ c ∧ ∀ t : View, 2 ≤ t.side → ‖A t‖ ≤ c

structure Paired (F G : Probe x y) : Prop where
  left : Light F
  right : Light G
  words : ∀ l, Twin (plane x y) (read F (word l)) (read G (mirror l))

def Seen (A B : Family) :=
  ∀ {x y : ℝ} {F G : Probe x y}, Paired F G → Twin (plane x y) (read F A) (read G B)

structure Echo (A B : Family) : Prop where
  left : Small A
  right : Small B
  seen : Seen A B

variable {A B X Y : Family} {F G : Probe x y}

theorem Small.add (ha : Small A) (hb : Small B) : Small (A+B) := by
  obtain ⟨c,hc,ha⟩ := ha
  obtain ⟨d,hd,hb⟩ := hb
  exact ⟨c+d,by positivity,fun t ht => (norm_add_le _ _).trans (add_le_add (ha t ht) (hb t ht))⟩

theorem Small.mul (ha : Small A) (hb : Small B) : Small (A*B) := by
  obtain ⟨c,hc,ha⟩ := ha
  obtain ⟨d,hd,hb⟩ := hb
  exact ⟨c*d,by positivity,fun t ht => (norm_mul_le _ _).trans
    (mul_le_mul (ha t ht) (hb t ht) (norm_nonneg _) hc)⟩

theorem Small.smul (ha : Small A) (z : ℂ) : Small (z • A) := by
  obtain ⟨c,hc,ha⟩ := ha
  refine ⟨‖z‖*c,by positivity,fun t ht => ?_⟩
  rw [Pi.smul_apply,norm_smul]
  gcongr; exact ha t ht

theorem Seen.add (ha : Seen A B) (hb : Seen X Y) : Seen (A+X) (B+Y) := by
  intro x y F G h
  unfold read
  simpa only [read,Pi.add_apply,map_add] using (ha h).add (hb h)

theorem Seen.smul (ha : Seen A B) (z : ℂ) : Seen (z • A) (star z • B) := by
  intro x y F G h
  unfold read
  simpa only [read,Pi.smul_apply,map_smul,smul_eq_mul] using (ha h).scale z

theorem Echo.add (ha : Echo A B) (hb : Echo X Y) : Echo (A+X) (B+Y) :=
  ⟨ha.left.add hb.left,ha.right.add hb.right,Seen.add ha.seen hb.seen⟩

theorem Echo.smul (ha : Echo A B) (z : ℂ) : Echo (z • A) (star z • B) :=
  ⟨ha.left.smul _,ha.right.smul _,Seen.smul ha.seen _⟩

theorem norm_word (l : List Letter) (t : View) : ‖word l t‖ ≤ 1 := by
  induction l with
  | nil => simp [word,View.op]
  | cons i l ih =>
    change ‖t.atom i * word l t‖ ≤ 1
    exact (norm_mul_le _ _).trans (by rw [View.atom,norm_σ,one_mul]; exact ih)

theorem echo_word (l : List Letter) : Echo (word l) (mirror l) := by
  have hh : Small (word l) := ⟨1,zero_le_one,fun t _ => norm_word l t⟩
  exact ⟨hh,hh.smul _,fun h => h.words l⟩

theorem word_append (l r : List Letter) : word (l++r) = word l * word r :=
  funext fun t => t.op_append l r

theorem mirror_append (l r : List Letter) : mirror (l++r) = mirror l * mirror r := by
  rw [mirror,word_append,List.length_append,pow_add,mirror,mirror]
  funext t
  simp only [Pi.smul_apply,Pi.mul_apply,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm ((-1:ℂ)^l.length)]

end PlaneSpin
end Kitaev
