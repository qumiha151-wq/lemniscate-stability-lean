import Migration.Carrier.LowMass.LowSolutionOperator

/-! # An exact right inverse for the three moving equations on the full frequency line -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingSolver

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
open LowHeight LowMass
variable {j : SpectralData.Part}
variable {x y₀ : Solution} {s r : ℝ → State}
variable {G₁ J₁ P₁ G₂ J₂ P₂ : ℝ → ℝ → ℂ}
variable {T₁ T₂ : Source →L[ℂ] Solution} {E₁ E₂ : Source →L[ℂ] Source}

theorem value_add (n : 2≤N) (a : 2≤k) (x y : Solution) (i : SpectralData.Part) (t q : ℝ) :
    SpectralData.value k N (x+y) i t q =
      SpectralData.value k N x i t q + SpectralData.value k N y i t q := by
  have v (g : Solution) := (profile_trace (output_profile k N g i) (part_int n a i)).int q
  unfold SpectralData.value
  rw [←inverse_add (v x) (v y)]
  exact congrArg (fun f => TimeFourier.inverse f t) (funext fun ξ => by
    simpa only [one_smul,one_mul] using spectral_linear k N 1 x y i ξ q)

theorem read_add (s r : ℝ → State) (t : ℝ) (j : Slot) (q : ℝ) :
    ((s+r) t).val j q=(s t).val j q+(r t).val j q := rfl

theorem record_add (n : 2≤N) (a : 2≤k) (h : Records k N d x s)
    (v : Records k N d y₀ r) :
    Records k N d (x+y₀) (s+r) := by
  constructor <;> intro t q <;> simp only [value_add n a,read_add]
  · rw [h.height,v.height]
  · rw [h.slope,v.slope]
  · rw [h.density,v.density,mul_add]
  · rw [h.turn,v.turn]
  · rw [h.scaled,v.scaled,mul_add]
  · linear_combination h.second t q + v.second t q
  · linear_combination h.current t q + v.current t q
  linear_combination h.quotient t q + v.quotient t q

theorem bare_add (δ : ℝ) (s r : ℝ → State) (t q : ℝ) :
    bare δ ((s+r) t) q = bare δ (s t) q+bare δ (r t) q := by
  simp only [bare,read_add]; ring

theorem equation_add (a : Equation d s G₁ J₁ P₁) (b : Equation d r G₂ J₂ P₂) :
    Equation d (s+r) (G₁+G₂) (J₁+J₂) (P₁+P₂) := by
  constructor
  · intro t q
    convert (a.first t q).add (b.first t q) using 1 <;> try rfl
    rw [read_add]
    simp only [Pi.add_apply,map_add]
    ring
  · intro t q
    rw [read_add,read_add,read_add]
    simp only [Pi.add_apply]
    linear_combination a.middle t q + b.middle t q
  intro t q
  dsimp only
  convert (a.last t q).add (b.last t q) using 1 <;> try rfl
  · funext x
    rw [bare_add]
    simp only [Pi.add_apply]
    ring
  rw [bare_add,read_add]
  simp only [Pi.add_apply]
  ring

end

/-! ## The partition gives exactly the identity plus the sum of the two defects -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
open LowHeight LowMass
variable {j : SpectralData.Part}
variable {x y₀ : Solution} {s r : ℝ → State}
variable {G₁ J₁ P₁ G₂ J₂ P₂ : ℝ → ℝ → ℂ}
variable {T₁ T₂ : Source →L[ℂ] Solution} {E₁ E₂ : Source →L[ℂ] Source}

def Solves (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (u : Source) (x : Solution) : Prop :=
  ∃ s : ℝ → State, Records k N d x s ∧ Equation d s
    (force (envelope k N) d u .G) (force (envelope k N) d u .J) (force (envelope k N) d u .P)

def RightInverse (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (T : Source →L[ℂ] Solution) : Prop :=
  ∀ u, Solves k N d u (T u)

theorem sum_force (n : 2≤N) (a : 2≤k) (d : ℝ → ℝ) (u v w : Source) (i : Row) :
    (fun t q => force (upperBand k N) d u i t q+force (envelope k N) d v i t q) +
    (fun t q => force (lowerBand k N) d u i t q+force (envelope k N) d w i t q) =
      force (envelope k N) d (u+(v+w)) i := by
  funext t q
  rw [(entire k N).force_add n a,(entire k N).force_add n a,force_partition n a d u]
  exact add_add_add_comm _ _ _ _

theorem merge (n : 2≤N) (a : 2≤k) (h : Lifts k N d (upperBand k N) T₁ E₁)
    (g : Lifts k N d (lowerBand k N) T₂ E₂) (u : Source) :
    Solves k N d (u+(E₁+E₂) u) ((T₁+T₂) u) := by
  obtain ⟨s,y,j⟩ := h u
  obtain ⟨r,z,m⟩ := g u
  have e := equation_add j m
  simp only [sum_force n a] at e
  exact ⟨s+r,record_add n a y z,e⟩

theorem invert_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (D : E →L[ℂ] E) (h : ‖D‖≤1/2) :
    ∃ R : E →L[ℂ] E, ‖R‖≤2 ∧ (∀ u, R u+D (R u)=u) ∧ ∀ u, R (u+D u)=u := by
  have a : IsUnit (1+D) := by
    have e : ‖-D‖<1 := by rw [norm_neg]; linarith
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one e
  obtain ⟨V,m⟩ := a
  let R := (V⁻¹).val
  have i (u : E) : R u+D (R u)=u := by
    change ((1+D)*R) u=u
    rw [←m,V.mul_inv]; rfl
  refine ⟨R,ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ?_,i,fun u => ?_⟩
  · intro u
    have v := D.le_of_opNorm_le h (R u)
    have j := norm_sub_norm_le (R u) u
    rw [show R u-u= -D (R u) from by nth_rw 2 [←i u]; abel,norm_neg] at j
    linarith
  change (R*(1+D)) u=u
  rw [←m,V.inv_mul]; rfl

end

/-! ## A uniform exact right inverse at the actual moving thickness -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
open LowHeight LowMass
variable {j : SpectralData.Part}
variable {x y₀ : Solution} {s r : ℝ → State}
variable {G₁ J₁ P₁ G₂ J₂ P₂ : ℝ → ℝ → ℂ}
variable {T₁ T₂ : Source →L[ℂ] Solution} {E₁ E₂ : Source →L[ℂ] Source}

theorem quarter : ∀ᶠ N in atTop, highSize N≤1/4 :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/100)).eventually
    (ge_mem_nhds (by norm_num : (0:ℝ)<1/4))

theorem repair (n : 2≤N) (a : 2≤k)
    (h : Lifts k N d (upperBand k N) T₁ E₁) (g : Lifts k N d (lowerBand k N) T₂ E₂)
    (e : ‖E₁+E₂‖≤1/2) :
    ∃ T : Source →L[ℂ] Solution, ‖T‖≤ (‖T₁‖+‖T₂‖)*2 ∧ RightInverse k N d T := by
  obtain ⟨R,v,w,_⟩ := invert_error (E₁+E₂) e
  refine ⟨(T₁+T₂).comp R,?_,fun u => ?_⟩
  · exact ((T₁+T₂).opNorm_comp_le R).trans (mul_le_mul (norm_add_le _ _) v
      (norm_nonneg _) (by positivity))
  have i := merge n a h g (R u)
  rw [w] at i
  exact i

theorem log_price (h : 0<C) (j : ℕ) : LogBound (fun N => C*Correction.loss j N) := by
  refine ⟨C,h,j,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with N n
  exact ⟨mul_nonneg h.le (Correction.loss_pos n j).le,le_rfl⟩

theorem moving_right_inverse (p : 0≤B) (c : ℕ → ℝ) (a : 2≤k) (r : k+55≤J) :
    ∃ C : ℝ, 0<C ∧ ∃ j : ℕ, ∀ᶠ N : ℝ in atTop,
      ∀ {d : ℝ → ℝ} {l : ℝ}, SlowHeat.Parameters.Control J N B c d l →
      ∃ T : Source →L[ℂ] Solution, ‖T‖≤C*Correction.loss j N ∧ RightInverse k N d T := by
  obtain ⟨A,i,x,y⟩ := upper_operators p c a r
  obtain ⟨D,m,z,w⟩ := lower_operators p c a r
  obtain ⟨C,h,j,v⟩ := ((log_price i x).add (log_price m z)).mul
    (LogBound.const (by norm_num : (0:ℝ)≤2))
  refine ⟨C,h,j,?_⟩
  filter_upwards [v,y,w,quarter,eventually_ge_atTop 2] with N cost u s q n
  intro d l t
  obtain ⟨T,E,o,e,b⟩ := u t
  obtain ⟨V,F,f,g,k₀⟩ := s t
  have k₁ : Lifts k N d (upperBand k N) T E :=
    fun v => ⟨highState k N d v,(b v).1,(b v).2.equation⟩
  have j₀ : ‖E+F‖≤1/2 := (norm_add_le E F).trans ((add_le_add (e.trans q) (g.trans q)).trans (by norm_num))
  obtain ⟨Z,j₁,j₂⟩ := repair n a k₁ k₀ j₀
  exact ⟨Z,j₁.trans ((mul_le_mul_of_nonneg_right (add_le_add o f)
    (by norm_num : (0:ℝ)≤2)).trans cost.2),j₂⟩

end

end MovingSolver

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingSolver.value_add
#print axioms MigrationGeometry.Carrier.MovingSolver.record_add
#print axioms MigrationGeometry.Carrier.MovingSolver.equation_add
#print axioms MigrationGeometry.Carrier.MovingSolver.sum_force
#print axioms MigrationGeometry.Carrier.MovingSolver.merge
#print axioms MigrationGeometry.Carrier.MovingSolver.invert_error
#print axioms MigrationGeometry.Carrier.MovingSolver.quarter
#print axioms MigrationGeometry.Carrier.MovingSolver.repair
#print axioms MigrationGeometry.Carrier.MovingSolver.moving_right_inverse
