import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

/-!
A finite orbit cannot run around in a thin tube when the transverse
splitting has at most one central direction, with multiplier +1.
-/

noncomputable section
namespace FiveQuestions.Tube
variable {ι : Type} [Fintype ι]

theorem no_growth (p : ι → Prop) (f : ι → ℝ) (g : ι → ι)
    (grow : ∀ i, p i → p (g i) ∧ f i < f (g i)) :
    ∀ i, ¬ p i := by
  classical
  intro i hi
  let t := Finset.univ.filter p
  have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image t f ht
  obtain ⟨hgj, hgt⟩ := grow j (Finset.mem_filter.mp hj).2
  exact (not_lt.mpr (hmax (g j) (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hgj⟩))) hgt

def size (u s c : ℝ) := max u (max s |c|)

structure Step (g : ι → ι) (u s c : ι → ℝ) (ε : ℝ) : Prop where
  expand : ∀ i, (1 + 3*ε) * u i - ε * size (u i) (s i) (c i) ≤ u (g i)
  control : ∀ i, s (g i) ≤ s i + ε * size (u i) (s i) (c i)
  center : ∀ i, |c (g i) - c i| ≤ ε * size (u i) (s i) (c i)

theorem cone (g : ι → ι) (u s c : ι → ℝ)
    {ε : ℝ} (hε : 0 < ε) (H : Step g u s c ε) (i : ι) :
    ¬ (0 < u i ∧ s i ≤ u i ∧ |c i| ≤ u i) := by
  refine no_growth (fun j => 0 < u j ∧ s j ≤ u j ∧ |c j| ≤ u j) u g ?_ i
  rintro j ⟨hj, hs, hc⟩
  have h : size (u j) (s j) (c j) = u j := max_eq_left (max_le hs hc)
  have a := H.expand j
  have b := H.control j
  have d := H.center j
  rw [h] at a b d
  have e := mul_pos hε hj
  have hg : u j + ε * u j < u (g j) := by linarith
  have hc' := abs_le.mp hc
  have hd' := abs_le.mp d
  exact ⟨⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩,
    by linarith⟩

/-- The scalar increment must vanish if its relative change is always small. -/
theorem center_constant (g : ι → ι) (x c : ι → ℝ)
    (hc : ∀ i, c i = x (g i) - x i) {ε : ℝ} (he : ε < 1)
    (slow : ∀ i, |c (g i) - c i| ≤ ε * |c i|) : ∀ i, c i = 0 := by
  have hp : ∀ i, ¬ 0 < c i := by
    refine no_growth (fun j => 0 < c j) x g ?_
    intro j hj
    have a := (abs_le.mp (slow j)).1
    rw [abs_of_pos hj] at a
    have h := mul_lt_mul_of_pos_right he hj
    exact ⟨by linarith, by linarith [hc j]⟩
  have hm : ∀ i, ¬ c i < 0 := by
    refine no_growth (fun j => c j < 0) (fun j => -x j) g ?_
    intro j hj
    have a := (abs_le.mp (slow j)).2
    rw [abs_of_neg hj] at a
    have h := mul_lt_mul_of_pos_right he (neg_pos.mpr hj)
    exact ⟨by linarith, by linarith [hc j]⟩
  exact fun i => le_antisymm (le_of_not_gt (hp i)) (le_of_not_gt (hm i))

/-- Use g and h for the two shifts on a periodic sequence. The three entries
are the unstable norm, the stable norm, and the increment of an adapted
center coordinate. The purely hyperbolic case takes x and c identically zero. -/
theorem no_subharmonics (g h : ι → ι) (u s x c : ι → ℝ)
    {ε : ℝ} (hε : 0 < ε) (he : ε < 1) (hu : ∀ i, 0 ≤ u i)
    (hs : ∀ i, 0 ≤ s i) (hc : ∀ i, c i = x (g i) - x i)
    (F : Step g u s c ε) (B : Step h s u c ε) :
    ∀ i, u i = 0 ∧ s i = 0 ∧ c i = 0 := by
  have hub (i : ι) : u i ≤ |c i| ∧ s i ≤ |c i| := by
    have f := cone g u s c hε F i
    have b := cone h s u c hε B i
    rcases le_total (s i) (u i) with a | a
    · have d : u i ≤ |c i| := le_of_not_gt fun bad =>
        f ⟨(abs_nonneg _).trans_lt bad, a, bad.le⟩
      exact ⟨d, a.trans d⟩
    · have d : s i ≤ |c i| := le_of_not_gt fun bad =>
        b ⟨(abs_nonneg _).trans_lt bad, a, bad.le⟩
      exact ⟨a.trans d, d⟩
  have cc : ∀ i, c i = 0 := by
    refine center_constant g x c hc he ?_
    intro i
    have eq : size (u i) (s i) (c i) = |c i| := by
      unfold size
      rw [max_eq_right (hub i).2, max_eq_right (hub i).1]
    simpa only [eq] using F.center i
  intro i
  have d := hub i
  rw [cc, abs_zero] at d
  exact ⟨le_antisymm d.1 (hu i), le_antisymm d.2 (hs i), cc i⟩

#print axioms no_growth
#print axioms cone
#print axioms center_constant
#print axioms no_subharmonics
end FiveQuestions.Tube
