module

public import Chiral.PlaneCuts

/-!
# Wick contraction on a spin vacuum with optional occupation at zero energy
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {g : Gauge L} {i j : Strip} {p q : Tile} {a b : Axis}
variable {t : View} {k : Gauge t.side} {z w : ℂ}

variable {x y κ τ d u ε : ℝ} {P Q X : Obs L}

open Topology
variable {s : Sample x y} {m n : ℕ}

variable {l v w' : List Strip}


def tint (l : List Strip) := (l.map fun i => colorSign i.2).prod

theorem tint_cons (i : Strip) (v : List Strip) : tint (i::v) = colorSign i.2*tint v := rfl
theorem tint_append (l v : List Strip) : tint (l++v) = tint l*tint v := by simp [tint]

namespace Sample
variable (s : Sample x y)

def mon (l : List Strip) := (l.map (s.t.gammaAt s.k)).prod

theorem mon_append (l v : List Strip) : s.mon (l++v) = s.mon l*s.mon v := by simp [mon]
theorem mon_cons (i : Strip) (l : List Strip) : s.mon (i::l) = s.t.gammaAt s.k i*s.mon l := rfl

theorem mon_le (l : List Strip) : ‖s.mon l‖ ≤ 1 := by
  induction l with
  | nil => simp [mon]
  | cons i l ih =>
    rw [mon_cons]
    exact (norm_mul_le _ _).trans (by rw [s.gamma_norm,one_mul]; exact ih)

def expect (l : List Strip) := mean (plus s.R) (s.mon l)
def factor (u : ℝ) (i j : Strip) := 2*entry s.t s.k (s.half u) i j

def stripOff (u : ℝ) (i : Strip) : List Strip → Op (Space s.t.side ⊕ Space s.t.side)
  | [] => 0
  | j::l => s.factor u i j • s.mon l - s.t.gammaAt s.k j * stripOff u i l

theorem comb_kill (hu : 0 < u) (i : Strip) : s.comb u i * plus s.R = 0 := by
  rw [comb,Matrix.smul_mul,half,cut,annihilate_square (s.vacuum hu) _,smul_zero]

theorem remove (hu : 0 < u) (i : Strip) (l : List Strip) :
    s.stripOff u i l * plus s.R = s.comb u i * s.mon l * plus s.R := by
  induction l with
  | nil => simp [stripOff,mon,s.comb_kill hu]
  | cons j l ih =>
    have hh : s.factor u i j • s.mon l =
        (s.comb u i*s.t.gammaAt s.k j + s.t.gammaAt s.k j*s.comb u i)*s.mon l := by
      rw [s.cross_comb,Matrix.smul_mul,two_mul,factor,mul_comm (2:ℂ),mul_smul,
        two_smul]
    rw [stripOff,sub_mul,mul_assoc _ (s.stripOff u i l),ih,hh,add_mul,add_mul,mon_cons]
    simp only [mul_assoc,add_sub_cancel_right]

def shortened (u : ℝ) (i : Strip) (p l : List Strip) :=
  mean (plus s.R) (s.mon p*s.stripOff u i l)

theorem shortened_cons (u : ℝ) (i j : Strip) (p l : List Strip) :
    s.shortened u i p (j::l) =
      s.factor u i j * s.expect (p++l) + -s.shortened u i (p++[j]) l := by
  rw [shortened,stripOff,mul_sub,Matrix.mul_smul,mean_sub,mean_smul,expect,mon_append,
    shortened,mon_append,mon_cons,sub_eq_add_neg]
  simp [mon,mul_assoc]

theorem shortened_close (hx : Near x) (hy : Near y) (hu : 0 < u) (hv : u ≤ 1)
    (hL : 1 ≤ (s.t.side:ℝ)*u) (i : Strip) (l : List Strip) :
    ‖s.expect (i::l)-s.shortened u i [] l‖ ≤ amplitude u := by
  have he := s.remainder hx hy hu hv hL i (s.mon l) (s.mon_le l)
  rw [expect,mon_cons,shortened,show s.mon [] = 1 from rfl,one_mul]
  have hh : mean (plus s.R) (s.stripOff u i l) =
      mean (plus s.R) (s.comb u i*s.mon l+s.mon l*s.comb u i) := by
    rw [mean_comm,mean_comm (plus s.R),mean,mean,s.remove hu,add_mul,
      mul_assoc (s.mon l),s.comb_kill hu,mul_zero,add_zero]
  rwa [hh]

end Sample

end PlaneSpin
end Kitaev
