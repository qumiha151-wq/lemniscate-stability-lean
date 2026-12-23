import Migration.Carrier.TimeSynthesis.TransferEstimates

/-! # Exact time-dependent synthesis with continuous dependence on the spatial parameter -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TimeSynthesis

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {i j k J : ℕ} {A B C H R S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
open SlowHeat
variable {d : ℝ → ℝ} {c : ℕ → ℝ}
variable {E : Type} [TopologicalSpace E] [FirstCountableTopology E]
variable {F : E → ℝ → ℂ} {Y : E → ℝ}

theorem residual_joint (s : Run a b l J C S V g) (r : 1≤J)
    (h : ∀ z, OnBand a b J H (F z)) (w : ∀ x ∈ Icc a b, Continuous (fun z => F z x)) :
    Continuous (fun p : E × ℝ => tailSpectrum g l (F p.1) p.2) := by
  simp only [tailSpectrum,formula]
  apply continuous_of_dominated (bound:=fun t => H*|g t-l|)
  · intro p
    exact (kernel_integrable (s.rem_bound (h p.1) r).1 _).aestronglyMeasurable
  · intro p
    refine Eventually.of_forall fun t => ?_
    rw [norm_mul,kernel_norm,one_mul]
    exact (h p.1).lipschitz r (s.inside t) s.limit
  · exact s.dist.abs.const_mul _
  refine Eventually.of_forall fun t => ?_
  exact Continuous.mul (by unfold kernel; fun_prop)
    (((w _ (s.inside t)).comp continuous_fst).sub ((w _ s.limit).comp continuous_fst))

theorem actual_joint (p : 1≤N) (r : 1≤J) (v : Parameters.Control J N B c d l)
    (h : ∀ z, Admits N A S (F z)) (u : 1≤S)
    (w : ∀ x ∈ Icc (lower N) (upper N), Continuous (fun z => F z x)) :
    Continuous (fun q : E × ℝ => shifts d l (F q.1) q.2) := by
  have n := zero_lt_one.trans_le p
  obtain ⟨_,e,y⟩ := log_range v n
  have b := residual_joint (actual_run p r v) r (fun z => (h z).band p u J)
    (fun x i => w _ (log_window n i))
  have a (z : E) : tailSpectrum (SlowHeat.logOf d) (log l) (family (F z)) =
      shifts d l (F z) := by
    unfold tailSpectrum shifts
    congr 1
    funext t
    rw [remainder,family,family,SlowHeat.logOf,exp_log (y t),exp_log e]
  simp only [a] at b
  exact b

theorem enlargement (u : Admits N A S f) (h : A≤H) : Admits N H S f :=
  fun x v => (u x v).mono h le_rfl

end

/-! ## From slice estimates to an exact time-dependent phase integral -/

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {i j k J : ℕ} {A B C H R S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
open SlowHeat
variable {d : ℝ → ℝ} {c : ℕ → ℝ}
open TimeAlgebra
variable {X : ℝ → ℝ} {F : ℝ → ℝ → ℂ} {ℓ : ℕ}

def spread (J : ℕ) (N B : ℝ) (c : ℕ → ℝ) (A S : ℝ) :=
  MovingDensity.major A S J * (1+2*distance J c B N)

def sweep (d : ℝ → ℝ) (l : ℝ) (F : ℝ → ℝ → ℂ) :=
  synthesize (fun η => F η l) (fun η => shifts d l (F η))

theorem from_slices (n : 1≤N) (r : 2≤J) (v : Parameters.Control J N B c d l)
    (u : 1≤S) (h : ∀ η, Admits N (A*X η) S (F η)) (p : 0≤A) (e : ∀ η, X η≤1)
    (w : ∀ x ∈ Icc (lower N) (upper N), Continuous (fun η => F η x)) :
    Family J A (spread J N B c A S) (rate J (cap J c)*speed N)
       X (fun η => F η l) (fun η => shifts d l (F η)) ∧
    ∀ η t, F η l+inverse (shifts d l (F η)) t = F η (d t) := by
  have y (η : ℝ) := (h η).kernel n u r v
  refine ⟨⟨?_,w _ (log_range v (zero_lt_one.trans_le n)).1,fun η => (y η).tail,?_⟩,
    fun η => (y η).exact_at⟩
  · exact actual_joint n (by omega) v
      (fun η => enlargement (h η) (mul_le_of_le_one_right p (e η))) u w
  intro η
  rw [show spread J N B c A S*X η =
      MovingDensity.major (A*X η) S J * (1+2*distance J c B N) by
    unfold spread MovingDensity.major
    ring]
  exact (y η).decay

theorem sweep_formula (n : 2≤N) (r : 49≤J) (v : Parameters.Control J N B c d l)
    (u : 1≤S) (h : ∀ η, Admits N (A*X η) S (F η)) (p : 0≤A) (e : ∀ η, X η≤1)
    (w : ∀ x ∈ Icc (lower N) (upper N), Continuous (fun η => F η x)) (a : Integrable X) :
    Continuous (sweep d l F) ∧ Integrable (sweep d l F) ∧
    ∀ t, inverse (sweep d l F) t = inverse (fun η => F η (d t)) t := by
  obtain ⟨i,s⟩ := from_slices (by linarith) (by omega) v u h p e w
  have f := rate_one (cap_one J c) J
  exact ⟨i.continuous n f r a,i.integrable n f r a,
    i.representation n f r a (fun η t => F η (d t)) s⟩

end

/-! ## Joint dependence on an arbitrary auxiliary parameter -/

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {i j k J : ℕ} {A B C H R S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
open SlowHeat
variable {d : ℝ → ℝ} {c : ℕ → ℝ}
open TimeAlgebra
variable {X : ℝ → ℝ} {F : ℝ → ℝ → ℂ} {ℓ : ℕ}
variable {Z : Type} [TopologicalSpace Z] [FirstCountableTopology Z]
variable {G : ℝ → Z → ℝ → ℂ}

theorem sweep_joint (n : 1≤N) (r : 2≤J) (v : Parameters.Control J N B c d l)
    (u : 1≤S) (h : ∀ η q, Admits N (A*X η) S (G η q)) (p : 0≤A) (e : ∀ η, X η≤1)
    (w : ∀ x ∈ Icc (lower N) (upper N), Continuous (fun z : ℝ × Z => G z.1 z.2 x))
    (a : Integrable X) :
    Continuous (fun z : ℝ × Z => sweep d l (fun η => G η z.2) z.1) := by
  have i := actual_joint (E:=ℝ × Z) (F:=fun z => G z.1 z.2) n (by omega) v
    (fun z => enlargement (h _ _) (mul_le_of_le_one_right p (e z.1))) u w
  simp only [sweep,synthesize,Pi.add_apply,mix]
  apply Continuous.add (w _ (log_range v (zero_lt_one.trans_le n)).1)
  apply Continuous.const_mul
  apply continuous_of_dominated (bound:=fun η => spread J N B c A S * X η)
  · intro z
    have m : Continuous (fun η : ℝ => ((η,z.2),z.1-η)) := by fun_prop
    exact (i.comp m).aestronglyMeasurable
  · intro z
    refine Eventually.of_forall fun η => ?_
    apply (((h η z.2).kernel n u r v).decay.zeroth _).trans_eq
    unfold spread MovingDensity.major
    ring
  · exact a.const_mul _
  refine Eventually.of_forall fun η => ?_
  have m : Continuous (fun z : ℝ × Z => ((η,z.2),z.1-η)) := by fun_prop
  have D := i.comp m
  simpa only [Function.comp_def] using D

theorem spread_nonneg (n : 1≤N) (v : Parameters.Control J N B c d l)
    (u : 1≤S) (p : 0≤A) : 0≤spread J N B c A S := by
  have y : 0≤B := (integral_nonneg fun _ => abs_nonneg _).trans v.distance
  have m := log_nonneg n
  have z := zero_le_one.trans (cap_one J c)
  unfold spread distance
  exact mul_nonneg (MovingDensity.major_nonneg p (by linarith) _) (by positivity)

def cost (J k : ℕ) (N B : ℝ) (c : ℕ → ℝ) (A S : ℝ) :=
  A+factor k N*(expense k (rate J (cap J c))*spread J N B c A S)

theorem sweep_estimate (n : 2≤N) (r : k+48≤J) (v : Parameters.Control J N B c d l)
    (u : 1≤S) (h : ∀ η, Admits N (A*weight ℓ k N η) S (F η)) (p : 0≤A)
    (w : ∀ x ∈ Icc (lower N) (upper N), Continuous (fun η => F η x))
    (a : 1≤k) (m : ℓ≤2) (ξ : ℝ) :
    ‖sweep d l F ξ‖ ≤ cost J k N B c A S * weight ℓ k N ξ := by
  have f := (from_slices (by linarith) (by omega) v u h p (weight_le_one m k N) w).1
  exact f.bound n a m (spread_nonneg (by linarith) v u p) (rate_one (cap_one J c) J) r ξ

end

end TimeSynthesis

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TimeSynthesis.residual_joint
#print axioms MigrationGeometry.Carrier.TimeSynthesis.actual_joint
#print axioms MigrationGeometry.Carrier.TimeSynthesis.from_slices
#print axioms MigrationGeometry.Carrier.TimeSynthesis.sweep_formula
#print axioms MigrationGeometry.Carrier.TimeSynthesis.sweep_joint
#print axioms MigrationGeometry.Carrier.TimeSynthesis.spread_nonneg
#print axioms MigrationGeometry.Carrier.TimeSynthesis.sweep_estimate
