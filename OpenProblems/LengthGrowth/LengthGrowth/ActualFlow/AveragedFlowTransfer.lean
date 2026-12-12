import LengthGrowth.ActualFlow.AveragedLengthBound

/-! A geometric length bound conditional on the two scalar first-variation
bounds for the averaged quantities. The functions are indexed by the
physical time horizon, corresponding to radius T^(1/4). -/
noncomputable section
open Set
namespace LengthGrowth.ActualFlow.ForwardImmersion

def averagingPower (β T : ℝ) := T ^ ((2-β)/4)

structure AverageEstimates (c : ForwardImmersion) (β C M : ℝ)
    (H D : ℝ → ℝ) (K : ℝ → ℝ → ℝ) : Prop where
  control : 0≤C
  initial : H 0≤M
  entropy : ContinuousOn H (Ici 0)
  nonneg : ∀ s, 0≤s → 0≤H s
  cutoff : ∀ T, 0<T → ContinuousOn (K T) (Icc 0 T)
  atZero : ∀ T, 0<T → K T 0≤c.length 0
  missedLength : ∀ T, 0<T → ∀ s ∈ Icc 0 T,
    c.length s≤K T s + C * averagingPower β T * M
  rates : ∀ T, 0<T → ∀ s ∈ Ioo 0 T, ∃ k h : ℝ,
    HasDerivAt (K T) k s ∧ HasDerivAt H h s ∧ 0≤D s ∧ h≤-(D s)/4 ∧
    k≤C * averagingPower β T * D s +
      C * Real.sqrt (c.length s * averagingPower β T * D s / T)

theorem averaged_length_power (c : ForwardImmersion) {β C M : ℝ}
    {H D : ℝ → ℝ} {K : ℝ → ℝ → ℝ} (a : AverageEstimates c β C M H D K)
    {T : ℝ} (ht : 0<T) :
    ∀ s ∈ Icc 0 T, c.length s≤2*c.length 0+2*(C+4*(C+C^2))*T^((2-β)/4)*M :=
  Averaged.length_on_slab ht (Real.rpow_nonneg ht.le _) a.control
    ((a.nonneg 0 le_rfl).trans a.initial)
    c.length (K T) H D (c.length_continuousOn.mono Icc_subset_Ici_self)
    (a.cutoff T ht) (a.entropy.mono Icc_subset_Ici_self)
    (fun _ hs => (c.length_pos hs.1).le) (fun s hs => a.nonneg s hs.1)
    a.initial (a.atZero T ht) (a.missedLength T ht) (a.rates T ht)

theorem averaged_subhalf (c : ForwardImmersion) {β C M : ℝ}
    {H D : ℝ → ℝ} {K : ℝ → ℝ → ℝ} (a : AverageEstimates c β C M H D K)
    (hb : 0<β) (hb' : β≤1) :
    ∃ ε A : ℝ, 0<ε ∧ ε≤1/4 ∧ 0<A ∧
      ∀ t : ℝ, 1≤t → c.length t≤A*t^((1:ℝ)/2-ε) := by
  have l := c.length_pos (le_refl 0)
  have m := (a.nonneg 0 le_rfl).trans a.initial
  have hc := a.control
  refine ⟨β/4,2*c.length 0+2*(C+4*(C+C^2))*M,by positivity,by linarith,by positivity,?_⟩
  intro t ht
  have ht' : 0<t := by linarith
  have e : (1:ℝ)/2-β/4=(2-β)/4 := by ring
  rw [e]
  have h := c.averaged_length_power a ht' t ⟨ht'.le,le_rfl⟩
  have r : 1≤t^((2-β)/4) := Real.one_le_rpow ht (by linarith)
  linarith only [h,mul_le_mul_of_nonneg_left r l.le]

end LengthGrowth.ActualFlow.ForwardImmersion
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.averaged_subhalf
