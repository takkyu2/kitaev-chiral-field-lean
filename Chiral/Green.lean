module

public import Chiral.PencilRatio
public import Chiral.Fourier

/-!
# The periodic two-sublattice Green function as a discrete Fourier multiplier
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect
open Grid FluxBound
variable {d : Type} [Fintype d] [DecidableEq d] {L : ℕ} [NeZero L]

open Matter

def amplitude (k : Cell L) := 1 + root k.1 + root k.2
def fft (f : Cell L → ℂ) := dress (Grid.basis L) (diagonal f)
def hop (L : ℕ) [NeZero L] := fft (amplitude (L := L))
def weight (x : ℝ) (k : Cell L) : ℂ := (((x + bandSq k)⁻¹:ℝ):ℂ)
def green (L : ℕ) [NeZero L] (x : ℝ) := fft (weight (L := L) x)

theorem fft_one : fft (fun _ : Cell L => 1) = 1 := by
  rw [fft,diagonal_one,dress_one basis_unit]

theorem fft_add (f g : Cell L → ℂ) : fft (fun k => f k + g k) = fft f + fft g := by
  rw [fft,fft,fft,← dress_add,diagonal_add]

theorem fft_mul (f g : Cell L → ℂ) : fft f * fft g = fft (fun k => f k * g k) := by
  rw [fft,fft,← dress_mul basis_unit,diagonal_mul_diagonal]; rfl

theorem fft_star (f : Cell L → ℂ) : star (fft f) = fft (fun k => star (f k)) := by
  simp [fft,dress,star_eq_conjTranspose,diagonal_conjTranspose,mul_assoc]
  rfl

theorem fft_real (x : ℝ) (f : Cell L → ℂ) :
    x • fft f = fft (fun k => x * f k) := by
  rw [← Complex.coe_smul,fft,← dress_smul,← diagonal_smul]; rfl

theorem hop_eq (L : ℕ) [NeZero L] :
    hop L = 1 + translate ex 1 + translate ey 1 := by
  change fft (fun i : Cell L => 1+root i.1+root i.2) = _
  rw [fft_add,fft_add,fft_one,translate_basis,translate_basis]
  simp [fft,ex,ey,wave]

theorem green_star (L : ℕ) [NeZero L] (x : ℝ) : star (green L x) = green L x := by
  rw [green,fft_star]
  congr 1
  funext k
  simp [weight]

theorem hop_normal (L : ℕ) [NeZero L] : hop L * star (hop L) = star (hop L) * hop L := by
  simp only [hop,fft_star,fft_mul]
  congr 1
  ext k
  exact mul_comm _ _

theorem green_inverse (L : ℕ) [NeZero L] {x : ℝ} (hx : 0 < x) :
    pen x (hop L) * green L x = 1 := by
  rw [pen,hop,fft_star,fft_mul,← fft_one,fft_real,← fft_add,green,fft_mul]
  congr 1
  funext k
  have hn : 0 < x + bandSq k := add_pos_of_pos_of_nonneg hx (sq_nonneg _)
  have he : star (amplitude k) * amplitude k = (bandSq k : ℂ) := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rfl
  rw [mul_one,he,weight,← Complex.ofReal_add,← Complex.ofReal_mul,mul_inv_cancel₀ hn.ne',
    Complex.ofReal_one]

end Defect
end Kitaev
