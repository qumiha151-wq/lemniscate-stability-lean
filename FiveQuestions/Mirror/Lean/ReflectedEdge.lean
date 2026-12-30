import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Real Filter Topology Set

noncomputable section
namespace FiveQuestions.Mirror

/-- A positive increment from the left tail, without an assumed sign for D. -/
theorem tail_increase {D : ℤ → ℝ} {a : ℤ}
    (hd : Tendsto D atBot (𝓝 0)) (h : ∀ i, i ≤ a → D (i-1) < D i) :
    0 < D a := by
  have hle : 0 ≤ D (a-1) := by
    by_contra! hneg
    obtain ⟨i,hi,hia⟩ := ((hd.eventually (Ioi_mem_nhds hneg)).and
      (eventually_le_atBot (a-1))).exists
    change D (a-1) < D i at hi
    have inc : ∀ n : ℕ, i + n ≤ a → D i ≤ D (i + n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro hn
        refine le_trans (ih (by omega)) ?_
        have hstep := (h _ hn).le
        rw [show i + (↑(n+1 : ℕ) : ℤ) - 1 = i + n by omega] at hstep
        exact hstep
    have he : i + (↑(a-1-i).toNat : ℤ) = a - 1 := by omega
    have k := inc (a-1-i).toNat (by omega)
    rw [he] at k
    exact (not_le.mpr hi) k
  exact hle.trans_lt (h a le_rfl)

def wr (W Z : ℤ → ℝ) (i : ℤ) := W i * Z (i+1) - Z i * W (i+1)

/-- The variational solution stays positive through the reflection edge. -/
theorem comparison {W Z : ℤ → ℝ}
    (hw : ∀ i, i ≤ 1 → 0 < W i)
    (hz : ∀ᶠ i in atBot, 0 < Z i)
    (ht : Tendsto (wr W Z) atBot (𝓝 0))
    (hl : ∀ i, i ≤ 0 → 0 < Z i → wr W Z (i-1) < wr W Z i) :
    ∀ i, i ≤ 1 → 0 < Z i := by
  obtain ⟨b,hb⟩ := eventually_atBot.mp hz
  have step : ∀ n : ℕ, ∀ i : ℤ, i ≤ b + n → i ≤ 1 → 0 < Z i := by
    intro n
    induction n with
    | zero =>
      intro i h _
      exact hb i (by omega)
    | succ n ih =>
      intro i h hi
      have hd : 0 < wr W Z (i-1) := tail_increase ht (by
        intro j hj
        exact hl j (by omega) (ih j (by omega) (by omega)))
      unfold wr at hd
      rw [show i-1+1=i by omega] at hd
      have hp := mul_pos (ih (i-1) (by omega) (by omega)) (hw i hi)
      exact pos_of_mul_pos_right (by linarith only [hd, hp] : 0 < W (i-1) * Z i)
        (hw (i-1) (by omega)).le
  intro i hi
  exact step (i-b).toNat i (by omega) hi

theorem sin_chord {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ π) :
    cos b * (b-a) < sin b - sin a ∧ sin b - sin a < cos a * (b-a) := by
  obtain ⟨c,hc,h⟩ := exists_hasDerivAt_eq_slope sin cos hab
    continuous_sin.continuousOn (fun x _ => hasDerivAt_sin x)
  have hm : c ∈ Icc 0 π := ⟨ha.trans hc.1.le, hc.2.le.trans hb⟩
  have h1 := strictAntiOn_cos hm ⟨ha.trans hab.le,hb⟩ hc.2
  have h2 := strictAntiOn_cos ⟨ha,hab.le.trans hb⟩ hm hc.1
  rw [h] at h1 h2
  exact ⟨(lt_div_iff₀ (sub_pos.mpr hab)).mp h1, (div_lt_iff₀ (sub_pos.mpr hab)).mp h2⟩

theorem edge_chord {a b : ℝ} (ha : 0 < a) (hb : a < π) (h : a+b=2*π) :
    sin b - sin a < cos a * (b-a) := by
  have l := (sin_chord (a:=0) (b:=π-a) le_rfl
    (sub_pos.mpr hb) (by linarith)).1
  rw [sin_pi_sub, cos_pi_sub, sin_zero] at l
  rw [show b=2*π-a by linarith, sin_two_pi_sub]
  linarith

def diff (X : ℤ → ℝ) (i : ℤ) := X (i+1) - X i

structure HalfOrbit (a : ℝ) (X Z : ℤ → ℝ) : Prop where
  pos : 0 < a
  orbit : ∀ i, i ≤ 1 → diff X i - diff X (i-1) = a * sin (X i)
  variational : ∀ i, i ≤ 0 → diff Z i - diff Z (i-1) = a * cos (X i) * Z i
  band : ∀ i, i ≤ 0 → X i ∈ Ioo 0 π
  increasing : ∀ i, i ≤ 0 → 0 < diff X i
  edge : X 0 + X 1 = 2*π
  left : Tendsto X atBot (𝓝 0)
  tangent : Tendsto Z atBot (𝓝 0)
  forward : ∀ᶠ i in atBot, 0 < Z i

variable {a : ℝ} {X Z : ℤ → ℝ}

theorem wr_limit {Y Z : ℤ → ℝ} (hy : Tendsto Y atBot (𝓝 0))
    (hz : Tendsto Z atBot (𝓝 0)) : Tendsto (wr (diff Y) Z) atBot (𝓝 0) := by
  have shift : Tendsto (fun i : ℤ => i+1) atBot atBot :=
    tendsto_atBot_add_const_right _ 1 tendsto_id
  have hw : Tendsto (diff Y) atBot (𝓝 0) := by
    change Tendsto (fun i => Y (i+1) - Y i) atBot (𝓝 0)
    simpa [Function.comp_def] using (hy.comp shift).sub hy
  change Tendsto (fun i => diff Y i * Z (i+1) - Z i * diff Y (i+1)) atBot (𝓝 0)
  simpa [Function.comp_def] using (hw.mul (hz.comp shift)).sub (hz.mul (hw.comp shift))

theorem half_positive (h : HalfOrbit a X Z) : ∀ i, i ≤ 1 → 0 < Z i := by
  apply comparison (W:=diff X) _ h.forward (wr_limit h.left h.tangent)
  · intro i hi hzi
    have eq1 := h.orbit i (by omega)
    have eq2 := h.orbit (i+1) (by omega)
    rw [add_sub_cancel_right] at eq2
    have eq3 := h.variational i hi
    have l : sin (X (i+1)) - sin (X i) < cos (X i) * diff X i := by
      by_cases h0 : i=0
      · subst i
        exact edge_chord (h.band 0 le_rfl).1 (h.band 0 le_rfl).2 h.edge
      · exact (sin_chord (h.band i hi).1.le
          (sub_pos.mp (h.increasing i hi)) (h.band (i+1) (by omega)).2.le).2
    have hl : diff X (i+1) - 2*diff X i + diff X (i-1) <
        a * cos (X i) * diff X i := by
      linarith only [eq1, eq2, mul_lt_mul_of_pos_left l h.pos]
    unfold wr
    rw [sub_add_cancel]
    unfold diff at eq3
    rw [sub_add_cancel] at eq3
    linarith only [mul_lt_mul_of_pos_right hl hzi,
      congrArg (fun r => r * diff X i) eq3]
  · intro i hi
    by_cases h0 : i ≤ 0
    · exact h.increasing i h0
    have eq : i=1 := by omega
    subst i
    have e1 := h.orbit 1 le_rfl
    have e0 := h.orbit 0 (by decide)
    rw [show X 1=2*π-X 0 by linarith [h.edge], sin_two_pi_sub] at e1
    rw [sub_self] at e1
    linarith only [e1,e0,h.increasing (0-1) (by decide)]

theorem edge_transverse (h : HalfOrbit a X Z) : 0 < (Z 0 + Z 1)/2 := by
  have hz := half_positive h
  linarith only [hz 0 (by decide),hz 1 le_rfl]

theorem edge_slope (h : HalfOrbit 16 X Z) : 0 < Z 1 - Z 0 := by
  have hx : X 0 < π/2 := by
    by_contra! hn
    have hl := Real.mul_le_sin (x:=π-X 0)
      (by linarith [(h.band 0 le_rfl).2]) (by linarith)
    rw [sin_pi_sub] at hl
    have hk : (1:ℝ)/2 ≤ 2/π := by
      rw [le_div_iff₀ Real.pi_pos]
      linarith only [Real.pi_lt_four]
    have e := h.orbit 0 (by decide)
    have s := h.increasing (0-1) (by decide)
    have d := mul_le_mul_of_nonneg_right hk (by linarith [(h.band 0 le_rfl).2] : 0 ≤ π-X 0)
    have dw : diff X 0 = 2 * (π - X 0) := by
      change X 1 - X 0 = _
      linarith only [h.edge]
    linarith only [hl,e,s,d,dw,(h.band 0 le_rfl).2]
  have hx' : ∀ j : ℤ, j ≤ 0 → X j < π/2 := by
    have upper : ∀ n : ℕ, X (-(n : ℤ)) < π/2 := by
      intro n
      induction n with
      | zero => simpa using hx
      | succ n ih =>
        have lt := h.increasing (-(↑(n+1 : ℕ) : ℤ)) (by omega)
        unfold diff at lt
        rw [show -(↑(n+1 : ℕ) : ℤ)+1 = -(n : ℤ) by omega] at lt
        exact lt_trans (sub_pos.mp lt) ih
    intro j hj
    have hj' := upper (-j).toNat
    rwa [show -(↑(-j).toNat : ℤ) = j by omega] at hj'
  have lim : Tendsto (diff Z) atBot (𝓝 0) := by
    have shift : Tendsto (fun i : ℤ => i+1) atBot atBot :=
      tendsto_atBot_add_const_right _ 1 tendsto_id
    change Tendsto (fun i => Z (i+1) - Z i) atBot (𝓝 0)
    simpa [Function.comp_def] using (h.tangent.comp shift).sub h.tangent
  change 0 < diff Z 0
  apply tail_increase lim
  intro i hi
  have pos : 0 < cos (X i) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(h.band i hi).1,Real.pi_pos],hx' i hi⟩
  apply sub_pos.mp
  rw [h.variational i hi]
  exact mul_pos (mul_pos (by norm_num) pos) (half_positive h i (by omega))

#print axioms tail_increase
#print axioms comparison
#print axioms sin_chord
#print axioms edge_chord
#print axioms wr_limit
#print axioms half_positive
#print axioms edge_transverse
#print axioms edge_slope

end FiveQuestions.Mirror
