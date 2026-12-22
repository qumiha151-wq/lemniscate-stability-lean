import Migration.Carrier.Damped.ModeEstimates

/-! # Fourier reconstruction of space and time derivatives of the response -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Damped

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison
variable {a b d L ξ t r H M K : ℝ} {N m : ℤ} {i j k : ℕ}
variable {p q : ℤ → Paths a b} {f g u v : Wiener.Field a b}

variable (l : a ≤ b) (n : 0 < N) (hd : 0 < d) (uL : 0 < L)
  (s : OrderSum (LongPeriod.weight N) j p) (z : Cap N j f M)

open Classical in
def coefficients (N : ℤ) (f : Wiener.Field a b) : ℤ → Paths a b :=
  if h : ∃ p, OrderSum (LongPeriod.weight N) 0 p ∧ view N p = f then h.choose else 0

include n
theorem coefficients_view (u : OrderSum (LongPeriod.weight N) j p) :
    coefficients N (view N p) = p := by
  have h : ∃ q, OrderSum (LongPeriod.weight N) 0 q ∧ view N q = view N p :=
    ⟨p,(order_lower (weight_one N) (Nat.zero_le _) u).1,rfl⟩
  rw [coefficients,dif_pos h]
  exact Wiener.unique n h.choose_spec.1 u h.choose_spec.2

include z

theorem represent : view N (coefficients N f) = f := by
  obtain ⟨p,s,rfl,_⟩ := z
  rw [coefficients_view n s]

theorem summed : OrderSum (LongPeriod.weight N) j (coefficients N f) ∧
    orderNorm (LongPeriod.weight N) j (coefficients N f) ≤ M := by
  obtain ⟨p,s,rfl,e⟩ := z
  rw [coefficients_view n s]
  exact ⟨s,e⟩

theorem coefficients_sub (w : Cap N j g K) :
    coefficients N (f-g) = coefficients N f - coefficients N g := by
  have u := (summed n z).1
  have v := (summed n w).1
  apply Wiener.unique n (summed n (z.sub w)).1 (order_sub (long_weight N).nn u v).1
  rw [represent n (z.sub w),view_sub u v,represent n z,represent n w]

end

/-! ## A common physical interpretation on the closed cylinder -/

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison
variable {a b d L ξ t r H M K : ℝ} {N m : ℤ} {i j k : ℕ}
variable {p q : ℤ → Paths a b} {f g u v : Wiener.Field a b}

variable (l : a ≤ b) (n : 0 < N) (hd : 0 < d) (uL : 0 < L)
  (s : OrderSum (LongPeriod.weight N) j p) (z : Cap N j f M)

def atTime (l : a ≤ b) (f : Wiener.Field a b) (t x : ℝ) := f (projIcc a b l t,x)
def jet (i : ℕ) (f : Wiener.Field a b) : Wiener.Field a b :=
  fun y => iteratedDeriv i (Terminal.slice f y.1) y.2

theorem atTime_eq (l : a ≤ b) (f : Wiener.Field a b) (t : Icc a b) (x : ℝ) :
    atTime l f t x = f (t,x) := by rw [atTime,projIcc_of_mem _ t.property]

theorem zero_jet (f : Wiener.Field a b) : jet 0 f = f := by
  funext y; rw [jet,iteratedDeriv_zero]; rfl

theorem step_jet (f : Wiener.Field a b) (i : ℕ) (τ : Icc a b) :
    Terminal.slice (jet (i+1) f) τ = deriv (Terminal.slice (jet i f) τ) := by
  funext x
  simp only [Terminal.slice,jet,iteratedDeriv_succ]
  rfl

theorem closed_jet (s : ∀ i ≤ k, OrderSum (LongPeriod.weight N) j (scalarTerm N i p))
    (u : i ≤ k) : jet i (view N p) = view N (scalarTerm N i p) := by
  induction i with
  | zero => rw [zero_jet,scalar_zero]
  | succ i ih =>
    funext y
    let l := y.1.property.1.trans y.1.property.2
    change Terminal.slice (jet (i+1) (view N p)) y.1 y.2 = _
    rw [step_jet,ih (by omega),Terminal.slice_eq]
    exact (signal_space l y.2 (s i (by omega)) (s _ u) y.1).deriv.trans
      (signal_eq l _ _ _ _)

theorem field_regular (n : 0 < N) (z : Cap N j f M) :
    Continuous f ∧ ∀ τ, Function.Periodic (Terminal.slice f τ) ((N:ℝ)*(2*π)) := by
  obtain ⟨p,h,rfl,_⟩ := z
  have u (τ : Icc a b) : a ≤ b := τ.property.1.trans τ.property.2
  constructor
  · rw [continuous_iff_continuousAt]
    intro y
    have c := (signal_joint (u y.1) h).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd :
        Continuous (fun p : Cylinder a b => ((p.1:ℝ),p.2)))
    have e : view N p = fun r : Cylinder a b => signal N (u y.1) p r.1 r.2 :=
      funext fun r => (signal_eq (u y.1) N p r.1 r.2).symm
    rw [e]; exact c.continuousAt
  intro τ
  rw [Terminal.slice_eq]
  exact signal_cycle _ n _ _

end

/-! ## Recovering the time derivative from the mode law -/

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison
variable {a b d L ξ t r H M K : ℝ} {N m : ℤ} {i j k : ℕ}
variable {p q : ℤ → Paths a b} {f g u v : Wiener.Field a b}

variable (l : a ≤ b) (n : 0 < N) (hd : 0 < d) (uL : 0 < L)
  (s : OrderSum (LongPeriod.weight N) j p) (z : Cap N j f M)

def Time (l : a ≤ b) (u v : Wiener.Field a b) :=
  ∀ t ∈ Ioo a b, ∀ x,
    HasDerivAt (fun s => atTime l u s x) (atTime l v t x) t

def balance (N : ℤ) (d L : ℝ) (p q : ℤ → Paths a b) : ℤ → Paths a b :=
  (d:ℂ) • (p - ((L^4:ℝ):ℂ) • q - scalarTerm N 4 q)

theorem equation_mode (N : ℤ) (d L : ℝ) (p : ℤ → Paths a b) (m : ℤ) :
    Evolves (paths l N d L p m)
      (incl a b (balance N d L p (paths l N d L p) m)) := by
  have e : balance N d L p (paths l N d L p) m =
      (d:ℂ) • (p m - (price L (waveNo N m):ℂ) • paths l N d L p m) := by
    simp only [balance,Pi.smul_apply,Pi.sub_apply,scalarTerm,fourth_symbol,price,
      Complex.ofReal_add]
    ext t : 1
    simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul]
    ring
  rw [e]
  exact response_law _ _ _ _

theorem sequence_scale (c : ℂ) (s : OrderSum (LongPeriod.weight N) j p) :
    OrderSum (LongPeriod.weight N) j (c • p) :=
  (PhaseLinear.order_ratio (g:=c • p) s (fun i => norm_smul c (p i))).1

include s
theorem balance_sum (d L : ℝ) (h : OrderSum (LongPeriod.weight N) j q)
    (k : OrderSum (LongPeriod.weight N) j (scalarTerm N 4 q)) :
    OrderSum (LongPeriod.weight N) j (balance N d L p q) :=
  sequence_scale _ (order_sub (long_weight N).nn
    (order_sub (long_weight N).nn s (sequence_scale _ h)).1 k).1

theorem balance_value (d L : ℝ) (h : OrderSum (LongPeriod.weight N) j q)
    (k : OrderSum (LongPeriod.weight N) j (scalarTerm N 4 q)) :
    view N (balance N d L p q) =
      (d:ℂ) • (view N p - ((L^4:ℝ):ℂ) • view N q - view N (scalarTerm N 4 q)) := by
  rw [balance,view_smul,view_sub (order_sub (long_weight N).nn s (sequence_scale _ h)).1 k,
    view_sub s (sequence_scale _ h),view_smul]

include hd uL
theorem equation_time :
    let y := view N (paths l N d L p)
    Time l y ((d:ℂ) • (view N p - ((L^4:ℝ):ℂ) • y - jet 4 y)) := by
  intro y
  have h := paths_sum l hd uL s
  have g (i) (r : i ≤ 4) := (summed_gain l hd uL s r).1
  unfold y
  rw [closed_jet g le_rfl,← balance_value s _ _ h (g 4 le_rfl)]
  intro t u x
  exact signal_time l x h (balance_sum s d L h (g 4 le_rfl))
    (equation_mode l N d L p) u

end

end Damped

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Damped.coefficients_view
#print axioms MigrationGeometry.Carrier.Damped.coefficients_sub
#print axioms MigrationGeometry.Carrier.Damped.closed_jet
#print axioms MigrationGeometry.Carrier.Damped.field_regular
#print axioms MigrationGeometry.Carrier.Damped.equation_mode
#print axioms MigrationGeometry.Carrier.Damped.equation_time
