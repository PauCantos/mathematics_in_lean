import MIL.Common
import Mathlib.Data.Real.Basic

namespace C03S06

def ConvergesTo (s : ℕ → ℝ) (a : ℝ) :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |s n - a| < ε

example : (fun x y : ℝ ↦ (x + y) ^ 2) = fun x y : ℝ ↦ x ^ 2 + 2 * x * y + y ^ 2 := by
  ext
  ring

example (a b : ℝ) : |a| = |a - b + b| := by
  congr
  ring

example {a : ℝ} (h : 1 < a) : a < a * a := by
  convert (mul_lt_mul_right _).2 h
  · rw [one_mul]
  exact lt_trans zero_lt_one h

theorem convergesTo_const (a : ℝ) : ConvergesTo (fun x : ℕ ↦ a) a := by
  intro ε εpos
  use 0
  intro n nge
  rw [sub_self, abs_zero]
  apply εpos

theorem convergesTo_add {s t : ℕ → ℝ} {a b : ℝ}
      (cs : ConvergesTo s a) (ct : ConvergesTo t b) :
    ConvergesTo (fun n ↦ s n + t n) (a + b) := by
  intro ε εpos
  dsimp -- this line is not needed but cleans up the goal a bit.
  have ε2pos : 0 < ε / 2 := by linarith
  rcases cs (ε / 2) ε2pos with ⟨Ns, hs⟩
  rcases ct (ε / 2) ε2pos with ⟨Nt, ht⟩
  use max Ns Nt
  intro n hn
  have h1 := hs n (le_trans (le_max_left _ _) hn)
  have h2 := ht n (le_trans (le_max_right _ _) hn)
  have e : s n + t n - (a + b) = (s n - a) + (t n - b) := by ring
  rw [e]
  calc |s n - a + (t n - b)| ≤ |s n - a| + |t n - b| := abs_add _ _
    _ < ε := by linarith

theorem convergesTo_mul_const {s : ℕ → ℝ} {a : ℝ} (c : ℝ) (cs : ConvergesTo s a) :
    ConvergesTo (fun n ↦ c * s n) (c * a) := by
  by_cases h : c = 0
  · convert convergesTo_const 0
    · rw [h]
      ring
    rw [h]
    ring
  have acpos : 0 < |c| := abs_pos.mpr h
  intro ε εpos
  dsimp
  have hpos : ε / |c| > 0 := div_pos εpos acpos
  rcases cs _ hpos with ⟨N, hN⟩
  use N
  intro n hn
  have h1 := hN n hn
  have e : c * s n - c * a = c * (s n - a) := by ring
  rw [e, abs_mul]
  calc |c| * |s n - a| < |c| * (ε / |c|) := mul_lt_mul_of_pos_left h1 acpos
    _ = ε := by field_simp

theorem exists_abs_le_of_convergesTo {s : ℕ → ℝ} {a : ℝ} (cs : ConvergesTo s a) :
    ∃ N b, ∀ n, N ≤ n → |s n| < b := by
  rcases cs 1 zero_lt_one with ⟨N, h⟩
  use N, |a| + 1
  intro n hn
  have h1 := h n hn
  have e : |s n| ≤ |s n - a| + |a| := by
    calc |s n| = |(s n - a) + a| := by congr 1; ring
      _ ≤ |s n - a| + |a| := abs_add _ _
  linarith

theorem aux {s t : ℕ → ℝ} {a : ℝ} (cs : ConvergesTo s a) (ct : ConvergesTo t 0) :
    ConvergesTo (fun n ↦ s n * t n) 0 := by
  intro ε εpos
  dsimp
  rcases exists_abs_le_of_convergesTo cs with ⟨N₀, B, h₀⟩
  have Bpos : 0 < B := lt_of_le_of_lt (abs_nonneg _) (h₀ N₀ (le_refl _))
  have pos₀ : ε / B > 0 := div_pos εpos Bpos
  rcases ct _ pos₀ with ⟨N₁, h₁⟩
  use max N₀ N₁
  intro n hn
  have a0 := h₀ n (le_trans (le_max_left _ _) hn)
  have a1 := h₁ n (le_trans (le_max_right _ _) hn)
  rw [sub_zero] at a1 ⊢
  rw [abs_mul]
  calc |s n| * |t n| ≤ B * |t n| := mul_le_mul_of_nonneg_right a0.le (abs_nonneg _)
    _ < B * (ε / B) := mul_lt_mul_of_pos_left a1 Bpos
    _ = ε := by field_simp

theorem convergesTo_mul {s t : ℕ → ℝ} {a b : ℝ}
      (cs : ConvergesTo s a) (ct : ConvergesTo t b) :
    ConvergesTo (fun n ↦ s n * t n) (a * b) := by
  have h₁ : ConvergesTo (fun n ↦ s n * (t n + -b)) 0 := by
    apply aux cs
    convert convergesTo_add ct (convergesTo_const (-b))
    ring
  have := convergesTo_add h₁ (convergesTo_mul_const b cs)
  convert convergesTo_add h₁ (convergesTo_mul_const b cs) using 1
  · ext; ring
  ring

theorem convergesTo_unique {s : ℕ → ℝ} {a b : ℝ}
      (sa : ConvergesTo s a) (sb : ConvergesTo s b) :
    a = b := by
  by_contra abne
  have : |a - b| > 0 := by exact abs_pos.mpr (sub_ne_zero.mpr abne)
  let ε := |a - b| / 2
  have εpos : ε > 0 := by
    change |a - b| / 2 > 0
    linarith
  rcases sa ε εpos with ⟨Na, hNa⟩
  rcases sb ε εpos with ⟨Nb, hNb⟩
  let N := max Na Nb
  have absa : |s N - a| < ε := by exact hNa N (le_max_left _ _)
  have absb : |s N - b| < ε := by exact hNb N (le_max_right _ _)
  have : |a - b| < |a - b| := by 

    calc |a - b| = |(a - s N) + (s N - b)| := by congr 1; ring
      _ ≤ |a - s N| + |s N - b| := abs_add _ _
      _ = |s N - a| + |s N - b| := by rw [abs_sub_comm a]
      _ < ε + ε := add_lt_add absa absb
      _ = |a - b| := by show |a - b| / 2 + |a - b| / 2 = |a - b|; ring
  exact lt_irrefl _ this

section
variable {α : Type*} [LinearOrder α]

def ConvergesTo' (s : α → ℝ) (a : ℝ) :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |s n - a| < ε

end

