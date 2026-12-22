import Migration.Carrier.Corrector.FirstComparison

/-! # Simultaneous endpoint and integrated derivative estimates for the constant inverse -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TraceSpace

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison Damped
variable {a b d L ξ t r H M K A B D : ℝ} {N m : ℤ} {i j k : ℕ}
variable {p q : ℤ → Paths a b} {f g u v : Wiener.Field a b}
variable (l : a ≤ b) (n : 0 < N) (hd : 0 < d) (uL : 0 < L)

include hd
theorem source_mass (x : Paths a b) :
    timeMass a b (source l d x) = d * ‖incl a b x‖ := by
  have e := incl_norm_of_eq l (f:=(d:ℂ) • x) (g:=source l d x)
    (fun t => by simp [source,liftPath_eq])
  rw [← e,map_smul,norm_smul,Complex.norm_of_nonneg hd.le]

theorem path_estimates (hr : 0 < r) (x : Paths a b) :
    ‖responsePath l d r x‖ ≤ d * ‖incl a b x‖ ∧
    r * ‖incl a b (responsePath l d r x)‖ ≤ ‖incl a b x‖ := by
  have h := (kernel_bound (d*r) a b).estimates l
    (show Continuous (source l d x) from continuous_const.smul (liftPath_cont l x))
  have y := h.integral
  have z := h.point
  simp only [start,if_pos (mul_pos hd hr).le,abs_of_pos (mul_pos hd hr),one_mul,
    source_mass l hd] at y z
  refine ⟨path_bound (by positivity) (fun t => z _ t.property),?_⟩
  rw [incl_norm_of_eq l (g:=response (kernel (d*r)) a (source l d x)) (fun _ => rfl)]
  rw [mul_assoc] at y
  exact le_of_mul_le_mul_left y hd

end

/-! ## Summation in two distinct time norms -/

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison Damped
variable {a b d L ξ t r H M K A B D : ℝ} {N m : ℤ} {i j k : ℕ}
variable {p q : ℤ → Paths a b} {f g u v : Wiener.Field a b}
variable (l : a ≤ b) (n : 0 < N) (hd : 0 < d) (uL : 0 < L)

theorem dominated {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {p : ℤ → X} {q : ℤ → Y} (s : OrderSum (LongPeriod.weight N) j p)
    (d : ∀ m, ‖q m‖ ≤ M*‖p m‖) :
    OrderSum (LongPeriod.weight N) j q ∧ orderNorm (LongPeriod.weight N) j q ≤ M*orderNorm (LongPeriod.weight N) j p := by
  have h (m : ℤ) : LongPeriod.weight N m ^ j * ‖q m‖ ≤ M*(LongPeriod.weight N m ^ j * ‖p m‖) := by
    rw [mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (d m) (pow_nonneg ((long_weight N).nn _) _)
  have z := s.hasSum.mul_left M
  have u : OrderSum (LongPeriod.weight N) j q := Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (pow_nonneg ((long_weight N).nn _) _) (norm_nonneg _)) h z.summable
  exact ⟨u,hasSum_le h u.hasSum z⟩

theorem mass_sum (s : OrderSum (LongPeriod.weight N) j p) :
    OrderSum (LongPeriod.weight N) j (incl a b ∘ p) :=
  (Assembly.order_map (long_weight N).nn (incl a b) s).1

include hd uL
theorem incl_gain (N : ℤ) (p : ℤ → Paths a b) (k : i ≤ 4) (m : ℤ) :
    ‖incl a b (scalarTerm N i (paths l N d L p) m)‖ ≤ gain L i * ‖incl a b (p m)‖ := by
  let ξ := waveNo N m
  have c : 0 < price L ξ := by unfold price; positivity
  have t := (path_estimates l hd c (p m)).2
  rw [scalarTerm,map_smul,norm_smul,norm_pow,TwoModes.symbolN,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,gain,le_inv_mul_iff₀ (by positivity),← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (price_bound uL ξ k) (norm_nonneg _)).trans t


theorem mass_bound (s : OrderSum (LongPeriod.weight N) j p) (k : i ≤ 4) :
    orderNorm (LongPeriod.weight N) j (incl a b ∘ scalarTerm N i (paths l N d L p)) ≤
      gain L i * orderNorm (LongPeriod.weight N) j (incl a b ∘ p) :=
  (dominated (q:=incl a b ∘ scalarTerm N i (paths l N d L p))
    (mass_sum s) (incl_gain l hd uL N p k)).2

theorem trace_bound (s : OrderSum (LongPeriod.weight N) j p) :
    orderNorm (LongPeriod.weight N) j (paths l N d L p) ≤
      d * orderNorm (LongPeriod.weight N) j (incl a b ∘ p) :=
  (dominated (q:=paths l N d L p) (mass_sum s) (M:=d)
    (fun m => (path_estimates l hd (r:=price L (waveNo N m))
      (by unfold price; positivity) (p m)).1)).2

end

/-! ## From integral forces to strong traces on the closed cylinder -/

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison Damped
variable {a b d L ξ t r H M K A B D : ℝ} {N m : ℤ} {i j k : ℕ}
variable {p q : ℤ → Paths a b} {f g u v : Wiener.Field a b}
variable (l : a ≤ b) (n : 0 < N) (hd : 0 < d) (uL : 0 < L)

theorem finite_cap (h : Mass N j f M) : ∃ A, Cap N j f A := by
  obtain ⟨p,s,rfl,_⟩ := h
  exact ⟨_,p,s,rfl,le_rfl⟩

theorem finite_mass (h : Cap N j f M) : ∃ A, Mass N j f A := by
  obtain ⟨p,s,rfl,_⟩ := h
  exact ⟨_,p,s,rfl,le_rfl⟩

def Integrated (N : ℤ) (j : ℕ) (L : ℝ) (u : Wiener.Field a b) (M : ℝ) :=
  ∀ i ≤ 4, Mass N j (jet i u) (gain L i * M)

include n hd uL
theorem solve_mass (z : Mass N j f M) : Integrated N j L (solve l N d L f) M := by
  obtain ⟨p,s,rfl,h⟩ := z
  intro i k
  have a₁ : Cap N j (view N p) (orderNorm (LongPeriod.weight N) j p) :=
    ⟨p,s,rfl,le_rfl⟩
  rw [solve_jet l n hd uL a₁ k,coefficients_view n s]
  exact ⟨_,(summed_gain l hd uL s k).1,rfl,
    (mass_bound l hd uL s k).trans (mul_le_mul_of_nonneg_left h (gain_nn uL _))⟩

theorem solve_trace (z : Mass N j f M) : Cap N j (solve l N d L f) (d * M) := by
  obtain ⟨p,s,rfl,h⟩ := z
  rw [solve,coefficients_view n s]
  exact ⟨_,paths_sum l hd uL s,rfl,
    (trace_bound l hd uL s).trans (mul_le_mul_of_nonneg_left h hd.le)⟩

theorem sharp_mass (z : Mass N j f M) : Mass N j (jet 4 (solve l N d L f)) M := by
  simpa only [gain_top,one_mul] using solve_mass l n hd uL z 4 le_rfl

end

end TraceSpace

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TraceSpace.path_estimates
#print axioms MigrationGeometry.Carrier.TraceSpace.mass_bound
#print axioms MigrationGeometry.Carrier.TraceSpace.trace_bound
#print axioms MigrationGeometry.Carrier.TraceSpace.solve_mass
#print axioms MigrationGeometry.Carrier.TraceSpace.solve_trace
#print axioms MigrationGeometry.Carrier.TraceSpace.sharp_mass
