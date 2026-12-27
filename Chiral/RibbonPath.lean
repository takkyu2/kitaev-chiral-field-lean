module

public import Chiral.RibbonZone

/-!
# Connecting every site of a strip by a spin path inside it
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology Paths FluxBound Majorana
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {A B X Y : Obs L} {I : Finset (Site L)} {ε δ : ℝ}
variable {p q u v : Cell L} {a b : Bool} {s r n R : ℕ} {g k : Gauge L}
variable {x y m : ℝ} {P Q T : Obs L} {f : Bool → Bit}

theorem ext_step (h : X ∈ exterior (strip a p r)) (g : Gauge L) (b : Bool)
    (hu : width a p u ≤ r) (hv : width a p (u+step b) ≤ r) :
    Commute (segment u (u+step b)) (sector g * X * sector g) := by
  have hc := path_sector (Path.single u b) g
  have hh := ((hc.mul_right (ext_link h b hu hv)).mul_right hc).eq
  have hs := (path_sector (segment_path u (u+step b)) g).eq
  have hn : sg (g (u,b)) ≠ 0 := by cases g (u,b) <;> simp [sg]
  apply smul_right_injective (Obs L) hn
  dsimp only
  rw [← mul_assoc (link u b),← mul_assoc (link u b),link_sector,
    mul_assoc (sector g * X),← hc.eq,link_sector,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul] at hh
  rw [← mul_assoc,← mul_assoc,mul_assoc (sector g * X),← hs]
  exact hh

theorem ext_row (h : X ∈ exterior (strip a p r)) (g : Gauge L) (b : Bool)
    (hn : ∀ i ≤ n, width a p (u + lineCell L b i) ≤ r) :
    Commute (segment u (u + lineCell L b n)) (sector g * X * sector g) := by
  induction n with
  | zero =>
    have he : lineCell L b 0 = 0 := by cases b <;> simp [lineCell]
    simp [he]
  | succ n ih =>
    have ht := hn (n+1) le_rfl
    rw [line_succ,← add_assoc] at ht ⊢
    rw [← segment_mul u (u+lineCell L b n)]
    exact (ih (fun i hi => hn i (by omega))).mul_left (ext_step h g b (hn n (by omega)) ht)

theorem reverse {X : Obs L} (h : Commute (segment u v) X) :
    Commute (segment v u) X := by
  have hh := congrArg (fun Y => segment v u * Y * segment v u) h.eq
  simp only [← mul_assoc,segment_mul,segment_diag,one_mul] at hh
  rw [mul_assoc (segment v u * X),segment_mul,segment_diag,mul_one] at hh
  exact hh.symm

theorem ext_path (h : X ∈ exterior (strip a p r)) (g : Gauge L) (hq : width a p q ≤ r) :
    Commute (segment p q) (sector g * X * sector g) := by
  let u := if a then (p.1,q.2) else (q.1,p.2)
  have hu : width a p u ≤ r := by cases a <;> simpa [width,coord,u] using hq
  have hparallel : Commute (segment u q) (sector g * X * sector g) := by
    let n := (coord (!a) q - coord (!a) u).val
    have he : u + lineCell L (!a) n = q := by cases a <;> simp [n,u,lineCell,coord]
    have hh := ext_row (u := u) (n := n) h g (!a) (fun i _ => by rw [along]; exact hu)
    rwa [he] at hh
  rw [← segment_mul p u]
  refine Commute.mul_left ?_ hparallel
  rcases min_le_iff.mp hq with hn|hn
  · let n := (coord a p - coord a q).val
    have he : u + lineCell L a n = p := by cases a <;> simp [n,u,lineCell,coord]
    apply reverse
    have hh := ext_row (u := u) (n := n) h g a (by
      intro i hi
      have hg : p = u + lineCell L a i + lineCell L a (n-i) := by
        conv_lhs => rw [← he]
        rw [add_assoc]
        cases a <;> simp [lineCell,← Nat.cast_add,Nat.add_sub_of_le hi]
      rw [width_symm,hg]
      exact (across a _ (n-i)).trans (le_trans (Nat.sub_le n i) hn))
    rwa [he] at hh
  let n := (coord a q - coord a p).val
  have he : p + lineCell L a n = u := by cases a <;> ext <;> simp [n,u,lineCell,coord]
  have hh := ext_row (u := p) (n := n) h g a (fun i hi => (across a p i).trans (hi.trans hn))
  rwa [he] at hh

end Ribbon
end Kitaev
