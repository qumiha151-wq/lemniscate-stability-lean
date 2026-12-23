import Migration.Carrier.TimeSynthesis.HighFrequencyGain

/-! # Absolute Bochner synthesis in the common space of spatial derivatives and traces -/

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
variable {n i j k J : ℕ} {A B C H S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
open SlowHeat
variable {d : ℝ → ℝ} {c : ℕ → ℝ}
open MovingDensity
variable {x y K : ℝ} {w : ℂ} {P : Split}
variable {m δ : ℝ} {D : ℝ → Split} {X : ℝ → ℝ}
variable {G : ℝ → ℝ → ℝ → ℂ} {L : ℝ} {ℓ : ℕ}
open MigrationGeometry.Density
variable {η q : ℝ} {s : State} {u : Data}

theorem data_full (h : P.Five m K) (a : 0<δ) : Input δ m (P.load δ) K := by
  simpa only [iteratedDeriv_zero,Split.curve,exp_zero,mul_one,major,Nat.factorial_zero,
    Nat.cast_one,pow_zero,one_mul] using (h.fits a).input a 0

theorem mass_range (a : Params δ w) (q : ℝ) :
    δ^2≤‖wm δ q‖ ∧ ‖wm δ q‖≤1 := by
  have p := a.pos
  have b := a.small
  have z : 0≤1-δ^2 := by nlinarith
  have u : 0≤mass δ q := by unfold mass; positivity
  rw [←cast_mass,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg u,mass]
  have d : sin q^2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (abs_sin_le_one q)
  exact ⟨le_add_of_nonneg_left (by positivity),by nlinarith [mul_nonneg z (sub_nonneg.mpr d)]⟩

theorem μ_ge_one (η : ℝ) : 1≤μ η := one_le_sqrt.mpr (le_add_of_nonneg_right (abs_nonneg _))

theorem radius_le (a : Params δ w) (q : ℝ) : R δ q≤2 := by
  unfold R
  linarith [a.small,abs_sin_le_one q]

theorem weight_g (a : Params δ w) (η q : ℝ) : δ^2*W δ (μ η) .G q ≤ 2*μ η^2 := by
  rw [W,mul_add,←mul_div_assoc,mul_one]
  have z : δ^2/R δ q≤1 := (div_le_one (Rpos a.pos q)).mpr
    ((by nlinarith [a.small,a.pos] : δ^2≤δ).trans (Rge _ _))
  have u : δ^2≤1 := by nlinarith [a.small,a.pos]
  nlinarith [μ_ge_one η,mul_le_mul_of_nonneg_right u (μ_pos η).le]

theorem weight_j (a : Params δ w) (η q : ℝ) : W δ (μ η) .J q ≤ 3*μ η^2 := by
  rw [W]
  nlinarith [μ_ge_one η,mul_le_mul_of_nonneg_left (radius_le a q) (μ_pos η).le]

theorem bound_cos (q : ℝ) (z : ℂ) : ‖2*co q*z‖≤2*‖z‖ := by
  rw [norm_mul,norm_mul,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right zero_le_two (cos_norm _))
    (norm_nonneg _)

end

/-! ## Bounding the density derivative and the current derivative from the two equations -/

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {n i j k J : ℕ} {A B C H S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
open SlowHeat
variable {d : ℝ → ℝ} {c : ℕ → ℝ}
open MovingDensity
variable {x y K : ℝ} {w : ℂ} {P : Split}
variable {m δ : ℝ} {D : ℝ → Split} {X : ℝ → ℝ}
variable {G : ℝ → ℝ → ℝ → ℂ} {L : ℝ} {ℓ : ℕ}
open MigrationGeometry.Density
variable {η q : ℝ} {s : State} {u : Data}

theorem ratio_square (a : Params δ w) : δ^2≤1 := by nlinarith [a.pos,a.small]

theorem radius_square (a : Params δ w) (q : ℝ) : δ^2≤R δ q :=
  (by nlinarith [a.pos,a.small] : δ^2≤δ).trans (Rge _ _)

theorem bound_bq (a : Params δ w) (e : system δ w s=u)
    (h : Input δ (μ η) u K) (b : Caps δ (μ η) s K q) :
    δ^2*‖s.val .bq q‖ ≤ 12*(K*μ η^2) := by
  have y := (norm_pos_iff.mpr (a.mass_ne q))
  have m := mul_le_mul_of_nonneg_right (mass_range a q).1
    (norm_nonneg ((s.val .current q+u.val .J q)/wm δ q))
  rw [norm_div,mul_div_cancel₀ _ y.ne'] at m
  have r := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ a.pos.le (Rge δ q) 2) (norm_nonneg _)).trans b.r
  have i := mul_le_mul_of_nonneg_left (weight_j a η q) b.pos
  rw [eqJ a e q]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg δ)).trans
  rw [mul_add,norm_div]
  have l := mul_le_mul_of_nonneg_left (bound_cos q (s.val .r q)) (sq_nonneg δ)
  linarith only [m.trans (norm_add_le _ _),b.current,h.row .J q,r,i,l]

theorem bound_source (a : Params δ (frequency η)) (e : system δ (frequency η) s=u)
    (h : Input δ (μ η) u K) (b : Caps δ (μ η) s K q) :
    δ^2*‖s.val .source q‖ ≤ 5*(K*μ η^2) := by
  have i : δ^2*‖wm δ q*s.val .b q‖≤K := by
    rw [norm_mul]
    exact (mul_le_mul (radius_square a q)
      (mul_le_of_le_one_left (norm_nonneg _) (mass_range a q).2)
      (by positivity) (Rpos a.pos _).le).trans b.b
  have j : ‖2*(δ:ℂ)*co q*s.val .z q‖≤2*K := by
    rw [show (2:ℂ)*(δ:ℂ)*co q*s.val .z q=(δ:ℂ)*(2*co q*s.val .z q) by ring,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos a.pos]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [a.small])).trans
      ((bound_cos q _).trans (mul_le_mul_of_nonneg_left b.z zero_le_two))
  have l := h.row .P q
  rw [W] at l
  have o := l.trans (mul_le_mul_of_nonneg_left (radius_le a q) h.pos)
  have z : δ^2*‖wm δ q*s.val .b q+2*δ*co q*s.val .z q+u.val .P q‖ ≤ 5*K := by
    apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add_left (norm_add_le _ _) _)) (sq_nonneg δ)).trans
    linarith only [i,(mul_le_of_le_one_left (norm_nonneg _) (ratio_square a)).trans j,
      (mul_le_of_le_one_left (norm_nonneg _) (ratio_square a)).trans o]
  rw [eqP a e q,norm_mul,mul_left_comm]
  have g := frequency_upper η
  rw [← μ_sq] at g
  exact (mul_le_mul g z (by positivity) (sq_nonneg _)).trans_eq (by ring)

end

/-! ## A single norm estimate and absolute convergence in the closed space of compatible jets -/

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {n i j k J : ℕ} {A B C H S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
open SlowHeat
variable {d : ℝ → ℝ} {c : ℕ → ℝ}
open MovingDensity
variable {x y K : ℝ} {w : ℂ} {P : Split}
variable {m δ : ℝ} {D : ℝ → Split} {X : ℝ → ℝ}
variable {G : ℝ → ℝ → ℝ → ℂ} {L : ℝ} {ℓ : ℕ}
open MigrationGeometry.Density
variable {η q : ℝ} {s : State} {u : Data}

theorem all_slots (a : Params δ (frequency η)) (e : system δ (frequency η) s=u)
    (h : Input δ (μ η) u K) (b : Caps δ (μ η) s K q) (i : Slot) :
    δ^2*‖s.val i q‖ ≤ 12*(K*μ η^2) := by
  have i₁ := μ_ge_one η
  have i₂ : 1≤μ η^2 := one_le_pow₀ i₁
  have p := h.pos
  have j := mul_le_mul_of_nonneg_left (weight_j a η q) p
  have g : K ≤ K*μ η^2 := le_mul_of_one_le_right p i₂
  have z : 0≤K*μ η^2 := p.trans g
  have u₀ (v : ℂ) : δ^2*‖v‖≤‖v‖ := mul_le_of_le_one_left (norm_nonneg _) (ratio_square a)
  cases i
  · have m := (le_mul_of_one_le_left (norm_nonneg _) i₁).trans b.y
    linarith only [(u₀ _).trans m,g,z]
  · linarith only [(u₀ _).trans b.z,g,z]
  · have m := mul_le_mul_of_nonneg_left (weight_g a η q) p
    linarith only [m,mul_le_mul_of_nonneg_left b.zq (sq_nonneg δ),z]
  · have m := (mul_le_mul_of_nonneg_right (radius_square a q) (norm_nonneg _)).trans b.b
    linarith only [m,g,z]
  · exact bound_bq a e h b
  · have m := (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ a.pos.le (Rge δ q) 2) (norm_nonneg _)).trans b.r
    linarith only [m,j,z]
  · linarith only [(u₀ _).trans b.current,j,z]
  · linarith only [bound_source a e h b,z]

theorem state_bound (a : Params δ (frequency η)) (e : system δ (frequency η) s=u)
    (h : Input δ (μ η) u K) :
    ‖s‖ ≤ 12*(loss δ*K*μ η^2)/δ^2 := by
  have z := μ_pos η
  have x := a.estimate (s:=s) z (by rw [frequency_axis,μ_sq]) (e.symm ▸ h)
  have y := h.mono a.pos z (le_mul_of_one_le_left h.pos a.loss_ge)
  have g := y.pos
  have p : 0≤12*(loss δ*K*μ η^2)/δ^2 := by positivity
  rw [Submodule.coe_norm,pi_norm_le_iff_of_nonneg p]
  intro i
  apply (BoundedContinuousFunction.norm_le p).mpr
  intro q
  rw [le_div_iff₀ (sq_pos_of_pos a.pos),mul_comm]
  exact all_slots a e y (x.caps a.pos z q) i

theorem state_integrable {F : ℝ → State} {U : ℝ → Data} (n : 2≤N) (a : 2≤k)
    (p : ∀ η, Params δ (frequency η)) (c : Continuous F)
    (e : ∀ η, system δ (frequency η) (F η)=U η)
    (b : ∀ η, Input δ (μ η) (U η) (K*envelope k N η)) : Integrable F := by
  let _ : SecondCountableTopologyEither ℝ State := ⟨.inl inferInstance⟩
  apply ((TimeAlgebra.weight_integrable n a le_rfl).const_mul
    (12*loss δ*K/δ^2)).mono' c.aestronglyMeasurable
  refine Eventually.of_forall fun η => ?_
  apply (state_bound (p η) (e η) (b η)).trans_eq
  rw [TimeAlgebra.weight]
  ring

end

/-! ## Integrating the entire solution in the common domain and commuting every readout -/

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {n i j k J : ℕ} {A B C H S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
open SlowHeat
variable {d : ℝ → ℝ} {c : ℕ → ℝ}
open MovingDensity
variable {x y K : ℝ} {w : ℂ} {P : Split}
variable {m δ : ℝ} {D : ℝ → Split} {X : ℝ → ℝ}
variable {G : ℝ → ℝ → ℝ → ℂ} {L : ℝ} {ℓ : ℕ}
open MigrationGeometry.Density
variable {η q : ℝ} {s : State} {u : Data}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {F : ℝ → E}

def sumSpace (F : ℝ → E) (t : ℝ) : E :=
  TimeAlgebra.normalization • ∫ η, kernel (-t) η • F η

theorem sum_read (h : Integrable F) (j : E →L[ℂ] ℂ) (t : ℝ) :
    j (sumSpace F t) = TimeFourier.inverse (fun η => j (F η)) t := by
  have b : Continuous (kernel (-t)) := by unfold kernel; fun_prop
  have i : Integrable (fun η => kernel (-t) η • F η) :=
    h.bdd_smul 1 b.aestronglyMeasurable (Eventually.of_forall fun η => (kernel_norm _ _).le)
  rw [sumSpace,map_smul,← j.integral_comp_comm i]
  simp only [map_smul]
  rfl

theorem slot_sum {F : ℝ → State} (h : Integrable F) (i : Slot) (q t : ℝ) :
    (sumSpace F t).val i q = TimeFourier.inverse (fun η => (F η).val i q) t :=
  sum_read h (readState i q) t

theorem slot_int {F : ℝ → State} (h : Integrable F) (i : Slot) (q : ℝ) :
    Integrable (fun η => (F η).val i q) :=
  (readState i q).integrable_comp h

theorem Lines.integrals (h : Lines D X) (p : ∀ η, X η ≤ K*envelope k N η)
    (b : Thin N w) (r : δ ∈ Icc (lower N) (upper N)) (n : 2≤N) (a : 2≤k) :
    Integrable (fun η => all (D η) (frequency η) δ) ∧
    Integrable (fun η => reduced (D η) (frequency η) δ) := by
  have m (η : ℝ) := (b.on_line η).params r
  have z := (b.params r).pos
  exact ⟨state_integrable n a m (h.full_state b r) (fun η => (m η).right _)
    (fun η => (data_full (h.five η) z).mono z (μ_pos η) (p η)),
    state_integrable n a m (h.low_state b r) (fun η => (m η).right _)
      (fun η => ((h.five η).low_cost z (μ_pos η)).mono z (μ_pos η) (p η))⟩

def bundle (op : Split → ℂ → ℝ → State) (D : ℝ → Split) (d : ℝ → ℝ) (t : ℝ) :=
  sumSpace (fun η => op (D η) (frequency η) (d t)) t

theorem Lines.full_bundle (h : Lines D X) (p : ∀ η, X η ≤ K*envelope k N η)
    (b : Thin N w) (v : Parameters.Control J N B c d l) (n : 2≤N) (a : 2≤k)
    (i : Slot) (t q : ℝ) :
    (bundle all D d t).val i q = realize d (fullSlot D i) t q :=
  slot_sum (h.integrals p b (v.range t) n a).1 i q t

end

end TimeSynthesis

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TimeSynthesis.data_full
#print axioms MigrationGeometry.Carrier.TimeSynthesis.mass_range
#print axioms MigrationGeometry.Carrier.TimeSynthesis.weight_g
#print axioms MigrationGeometry.Carrier.TimeSynthesis.weight_j
#print axioms MigrationGeometry.Carrier.TimeSynthesis.bound_bq
#print axioms MigrationGeometry.Carrier.TimeSynthesis.bound_source
#print axioms MigrationGeometry.Carrier.TimeSynthesis.all_slots
#print axioms MigrationGeometry.Carrier.TimeSynthesis.state_bound
#print axioms MigrationGeometry.Carrier.TimeSynthesis.state_integrable
#print axioms MigrationGeometry.Carrier.TimeSynthesis.sum_read
#print axioms MigrationGeometry.Carrier.TimeSynthesis.slot_sum
#print axioms MigrationGeometry.Carrier.TimeSynthesis.slot_int
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Lines.integrals
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Lines.full_bundle
