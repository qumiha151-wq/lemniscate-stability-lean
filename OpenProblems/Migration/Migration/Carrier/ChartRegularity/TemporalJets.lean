import Migration.Carrier.ProfileConstruction.ActualChart

/-! # Joint continuity and finite time derivatives for the real correction -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace ChartRegularity

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier TimeAlgebra
open MovingDensity (State R Slot)
variable {N κ α t q a b C : ℝ} {k J j ℓ : ℕ}
variable {A : Correction.Setup} {s : ℝ → State} {x : SpectralData.Solution}
variable {p : Background} {F G : Field} {U : ℝ → ℝ → ℂ} {m : SlowHeat.Band}

def joint (F : Field) : Prop := Continuous (Function.uncurry F)
def timeD (F : Field) : Field := fun t q => deriv (fun v => F v q) t

theorem joint_size (n : 2≤N) (w : 2≤k) (l : ℓ≤2) (h : Size k N ℓ C F) : joint F := by
  obtain ⟨U,y,g⟩ := h
  have r : Continuous (fun v : ℝ × ℝ => inverse (fun ξ => U ξ v.2) v.1) := by
    unfold inverse
    apply Continuous.const_mul
    apply continuous_of_dominated (bound:=fun ξ => C * weight ℓ k N ξ)
    · exact fun v => (kernel_integrable (y.int v.2) (-v.1)).aestronglyMeasurable
    · exact fun v => Eventually.of_forall fun ξ => by
        rw [norm_mul,kernel_norm,one_mul]; exact g ξ v.2
    · exact (weight_integrable n w l).const_mul _
    refine Eventually.of_forall fun ξ => ?_
    exact Continuous.mul (by unfold kernel; fun_prop)
      (y.joint.comp (continuous_const.prodMk continuous_snd))
  exact (Complex.continuous_re.comp r).congr fun v => by
    change (inverse _ _).re=_
    rw [y.time]; rfl

def diffData (U : ℝ → ℝ → ℂ) (ξ q : ℝ) := (ξ:ℂ)*Complex.I*U ξ q

theorem weight_deriv (n : 2≤N) (ℓ k : ℕ) (ξ : ℝ) :
    |ξ| * weight ℓ (k+1) N ξ ≤ N^2 * weight ℓ k N ξ := by
  have l : 0<N := by linarith
  have b : |ξ| ≤ N^2*scale N ξ := by
    rw [scale,mul_add,mul_one,mul_div_cancel₀ _ (by positivity)]
    linarith [sq_nonneg N]
  apply le_trans (mul_le_mul_of_nonneg_right b (weight_pos _ _ _ _).le)
  have := (scale_pos N ξ).ne'
  rw [weight,weight,envelope,envelope,pow_succ]
  apply le_of_eq
  field_simp
  ring

theorem diff_bound (n : 2≤N) (h : ∀ ξ q, ‖U ξ q‖ ≤ C * weight ℓ (k+1) N ξ)
    (c : 0≤C) (ξ q : ℝ) :
    ‖diffData U ξ q‖ ≤ (C*N^2)*weight ℓ k N ξ := by
  rw [diffData,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  apply le_trans (mul_le_mul_of_nonneg_left (h ξ q) (abs_nonneg _))
  rw [mul_left_comm,mul_assoc C (N^2)]
  exact mul_le_mul_of_nonneg_left (weight_deriv n _ _ _) c

end

/-! ## Continuous temporal jets of the Fourier fields at every available order -/

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier TimeAlgebra
open MovingDensity (State R Slot)
variable {N κ α t q a b C : ℝ} {k J j ℓ : ℕ}
variable {A : Correction.Setup} {s : ℝ → State} {x : SpectralData.Solution}
variable {p : Background} {F G : Field} {U : ℝ → ℝ → ℂ} {m : SlowHeat.Band}

theorem time_size (n : 2≤N) (w : 2≤k) (l : ℓ≤2) (h : Size (k+1) N ℓ C F) :
    (∀ t q, HasDerivAt (fun r => F r q) (timeD F t q) t) ∧
    Size k N ℓ (C*N^2) (timeD F) := by
  have c := h.pos
  obtain ⟨U,y,u⟩ := h
  have i : Continuous (Function.uncurry (diffData U)) :=
    ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).mul y.joint
  have z (q : ℝ) : Integrable (fun ξ => diffData U ξ q) :=
    ((weight_integrable n w l).const_mul (C*N^2)).mono'
      (i.comp (continuous_id'.prodMk continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun ξ => diff_bound n u c ξ q)
  have r (t q : ℝ) : HasDerivAt (fun v => (F v q:ℂ))
      (inverse (fun ξ => diffData U ξ q) t) t :=
    (TimeSynthesis.inverse_deriv (y.int q) (z q) t).congr_of_eventuallyEq
      (Eventually.of_forall fun s => (y.time s q).symm)
  have a (t q : ℝ) : HasDerivAt (fun v => F v q) (timeD F t q) t :=
    (real_derivative (r t q)).differentiableAt.hasDerivAt
  exact ⟨a,_,⟨i,z,fun t q => (r t q).unique (a t q).ofReal_comp⟩,diff_bound n u c⟩

def TimeClass (j : ℕ) (F : Field) : Prop :=
  ∀ i≤j, joint (timeD^[i] F) ∧
    (i<j → ∀ t q, HasDerivAt (fun v => (timeD^[i] F) v q) ((timeD^[i+1] F) t q) t)

theorem time_class (n : 2≤N) (w : j+2≤k) (l : ℓ≤2) (h : Size k N ℓ C F) :
    TimeClass j F := by
  induction j generalizing F C k with
  | zero =>
    intro i a
    obtain rfl := Nat.eq_zero_of_le_zero a
    exact ⟨joint_size n (by omega) l h,fun b => by omega⟩
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨a,b⟩ := time_size n (by omega) l h
      intro i v
      cases i with
      | zero => exact ⟨joint_size n (by omega) l h,fun _ => a⟩
      | succ i =>
        have s := ih (by omega) b i (by omega)
        exact ⟨s.1,fun r => s.2 (by omega)⟩

theorem degree_le (i : SpectralData.Part) : degree i ≤ 2 := by
  cases i <;> try (rename_i u; cases u)
  all_goals decide

theorem field_time (n : 2≤N) (w : j+2≤k) (i : SpectralData.Part)
    (x : SpectralData.Solution) : TimeClass j (field k N i x) := by
  let _ : Valid k N := ⟨n,by omega⟩
  exact time_class n w (degree_le i) (field_size _ _)

theorem field_joint (n : 2≤N) (w : 2≤k) (i : SpectralData.Part)
    (x : SpectralData.Solution) : joint (field k N i x) :=
  (field_time (j:=0) n w i x 0 le_rfl).1

end

/-! ## Products and reciprocals preserve joint continuity of time derivatives -/

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier TimeAlgebra
open MovingDensity (State R Slot)
variable {N κ α t q a b C : ℝ} {k J j ℓ : ℕ}
variable {A : Correction.Setup} {s : ℝ → State} {x : SpectralData.Solution}
variable {p : Background} {F G : Field} {U : ℝ → ℝ → ℂ} {m : SlowHeat.Band}

namespace TimeClass

theorem cont (h : TimeClass j F) : joint F := (h 0 (Nat.zero_le _)).1

theorem mono (h : TimeClass j F) (a : ℓ≤j) : TimeClass ℓ F :=
  fun i b => ⟨(h i (b.trans a)).1,fun c => (h i (b.trans a)).2 (c.trans_le a)⟩

theorem deriv (h : TimeClass (j+1) F) (t q : ℝ) :
    HasDerivAt (fun v => F v q) (timeD F t q) t :=
  (h 0 (Nat.zero_le _)).2 (by omega) t q

theorem step (h : TimeClass (j+1) F) : TimeClass j (timeD F) :=
  fun i a => ⟨(h (i+1) (by omega)).1,fun b => (h (i+1) (by omega)).2 (by omega)⟩

theorem zero (c : joint F) : TimeClass 0 F := by
  intro i u
  obtain rfl := Nat.eq_zero_of_le_zero u
  exact ⟨c,fun h => by omega⟩

theorem succ (c : joint F) (d : ∀ t q, HasDerivAt (fun u => F u q) (G t q) t)
    (h : TimeClass j G) : TimeClass (j+1) F := by
  have e : timeD F=G := funext fun t => funext fun q => (d t q).deriv
  intro i u
  cases i with
  | zero => exact ⟨c,fun _ t q => by change HasDerivAt _ (timeD F t q) _; rw [e]; exact d t q⟩
  | succ i =>
    rw [←e] at h
    exact ⟨(h i (by omega)).1,fun b => (h i (by omega)).2 (by omega)⟩

theorem congr (h : TimeClass j F) (e : ∀ t q, F t q=G t q) : TimeClass j G := by
  rwa [←funext fun t => funext (e t)]

theorem add (h : TimeClass j F) (g : TimeClass j G) : TimeClass j (F+G) := by
  induction j generalizing F G with
  | zero => exact zero (Continuous.add h.cont g.cont)
  | succ j ih =>
    exact succ (Continuous.add h.cont g.cont) (fun t q => (h.deriv t q).add (g.deriv t q))
      (ih h.step g.step)

theorem neg (h : TimeClass j F) : TimeClass j (-F) := by
  induction j generalizing F with
  | zero => exact zero (Continuous.neg h.cont)
  | succ j ih =>
    exact succ (Continuous.neg h.cont) (fun t q => (h.deriv t q).neg) (ih h.step)

theorem mul (h : TimeClass j F) (g : TimeClass j G) : TimeClass j (F*G) := by
  induction j generalizing F G with
  | zero => exact zero (Continuous.mul h.cont g.cont)
  | succ j ih =>
    exact succ (Continuous.mul h.cont g.cont) (fun t q => (h.deriv t q).mul (g.deriv t q))
      ((ih h.step (g.mono (Nat.le_succ _))).add (ih (h.mono (Nat.le_succ _)) g.step))

theorem inv (h : TimeClass j F) (p : ∀ t q, F t q≠0) : TimeClass j F⁻¹ := by
  have c : joint F⁻¹ := Continuous.inv₀ h.cont (fun x => p x.1 x.2)
  induction j with
  | zero => exact zero c
  | succ j ih =>
    have z := ih (h.mono (Nat.le_succ _))
    refine succ c (G:= -timeD F*(F⁻¹*F⁻¹)) ?_ (h.step.neg.mul (z.mul z))
    intro t q
    apply ((h.deriv t q).inv (p t q)).congr_deriv
    simp only [Pi.mul_apply,Pi.inv_apply,Pi.neg_apply,div_eq_mul_inv,sq,mul_inv]

end TimeClass

end

/-! ## Real correction radius in the algebra of temporal jets -/

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier TimeAlgebra
open MovingDensity (State R Slot)
variable {N κ α t q a b C : ℝ} {k J j ℓ : ℕ}
variable {A : Correction.Setup} {s : ℝ → State} {x : SpectralData.Solution}
variable {p : Background} {F G : Field} {U : ℝ → ℝ → ℂ} {m : SlowHeat.Band}

theorem time_tick {d : ℝ → ℝ} (h : ContDiff ℝ j d) : TimeClass j (tick d) := by
  have e (i : ℕ) : timeD^[i] (tick d) = tick (iteratedDeriv i d) := by
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply',ih,iteratedDeriv_succ]; rfl
  intro i l
  rw [e,e]
  exact ⟨(h.continuous_iteratedDeriv i (by exact_mod_cast l)).comp continuous_fst,
    fun b t _ => by rw [iteratedDeriv_succ]; exact
      (h.differentiable_iteratedDeriv i (by exact_mod_cast b) t).hasDerivAt⟩

theorem time_space {g : ℝ → ℝ} (h : Continuous g) (j : ℕ) :
    TimeClass j (fun _ => g) := by
  have c : joint (fun _ => g) := h.comp continuous_snd
  cases j with
  | zero => exact TimeClass.zero c
  | succ j =>
    exact TimeClass.succ c (fun t q => hasDerivAt_const t (g q))
      (time_tick (d:=fun _ => 0) contDiff_const)

theorem time_radius (m : SlowHeat.Band) (J : ℕ) (N κ : ℝ) (h : j≤J) :
    TimeClass j (rad (thickness m J N κ)) :=
  (time_space continuous_sin.abs _).add (time_tick
    ((m.thick_smooth J (base N κ) (peak N)).of_le (by exact_mod_cast h)))

theorem radius_ne (m : SlowHeat.Band) (J : ℕ) (κ : ℝ) (n : 2≤N) (t q : ℝ) :
    rad (thickness m J N κ) t q ≠ 0 :=
  (TimeSynthesis.radius_positive ((base_pos (by linarith : 0<N) κ).trans_le
    (m.thick_range (peak_pos (by linarith : 0<N)).le J _ t).1) q).ne'

end

/-! ## All seven real coordinates, with both terms of each split norm -/

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier TimeAlgebra
open MovingDensity (State R Slot)
variable {N κ α t q a b C : ℝ} {k J j ℓ : ℕ}
variable {A : Correction.Setup} {s : ℝ → State} {x : SpectralData.Solution}
variable {p : Background} {F G : Field} {U : ℝ → ℝ → ℂ} {m : SlowHeat.Band}

structure TimePath (j : ℕ) (v : Correction.Path) : Prop where
  height : TimeClass j (fun t q => (v t q).Y)
  slope : TimeClass j (fun t q => (v t q).Yq)
  bend : TimeClass j (fun t q => (v t q).Yqq)
  strain : TimeClass j (fun t q => (v t q).B)
  turn : TimeClass j (fun t q => (v t q).A)
  quotient : TimeClass j (fun t q => (v t q).r)
  current : TimeClass j (fun t q => (v t q).U)

theorem path_jets (n : 2≤N) (r : j+2≤k) (v : j≤J)
    (h : SpectralData.Records k N (thickness m J N κ) x s) : TimePath j (path s) := by
  have f (i : SpectralData.Part) := field_time n r i x
  have y := coordinates h
  let d := rad (thickness m J N κ)
  have z : TimeClass j d := time_radius m J N κ v
  have p : ∀ t q, d t q ≠ 0 := radius_ne m J κ n
  have u := z.inv p
  refine ⟨(f .height).congr (fun t q => (y t q).height),
    (f .slope).congr (fun t q => (y t q).slope),
    ((u.mul (f (.second false))).add (f (.second true))).congr (fun t q => (y t q).second),
    (u.mul (f .density)).congr ?_,(f .turn).congr (fun t q => (y t q).turn),
    ((u.mul u).mul ((f (.quotient false)).add (z.mul (f (.quotient true))))).congr ?_,
    ((f (.current false)).add (z.mul (f (.current true)))).congr (fun t q => (y t q).current)⟩
  · intro t q
    change (d t q)⁻¹ * pieces k N x t q .density=_
    have e : pieces k N x t q .density=d t q*(path s t q).B := (y t q).density
    rw [e,inv_mul_cancel_left₀ (p t q)]
  · intro t q
    let a := pieces k N x t q
    have e : a (.quotient false)+d t q*a (.quotient true)=(d t q)^2*(path s t q).r :=
      (y t q).quotient
    change (d t q)⁻¹*(d t q)⁻¹*(a (.quotient false)+d t q*a (.quotient true))=_
    rw [e,←sq,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ (p t q))]

theorem corrected_jets [hk : Fact (2≤k)] (v : k+55≤A.J)
    (h : Solved k A.J A.κ A.N A.S p x s) : TimePath (k-2) (path s) := by
  have := hk.out
  exact path_jets A.window.large (by omega) (by omega) h.records

end

end ChartRegularity

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.ChartRegularity.joint_size
#print axioms MigrationGeometry.Carrier.ChartRegularity.weight_deriv
#print axioms MigrationGeometry.Carrier.ChartRegularity.diff_bound
#print axioms MigrationGeometry.Carrier.ChartRegularity.time_size
#print axioms MigrationGeometry.Carrier.ChartRegularity.time_class
#print axioms MigrationGeometry.Carrier.ChartRegularity.field_time
#print axioms MigrationGeometry.Carrier.ChartRegularity.field_joint
#print axioms MigrationGeometry.Carrier.ChartRegularity.TimeClass.succ
#print axioms MigrationGeometry.Carrier.ChartRegularity.TimeClass.mul
#print axioms MigrationGeometry.Carrier.ChartRegularity.TimeClass.inv
#print axioms MigrationGeometry.Carrier.ChartRegularity.time_tick
#print axioms MigrationGeometry.Carrier.ChartRegularity.time_space
#print axioms MigrationGeometry.Carrier.ChartRegularity.time_radius
#print axioms MigrationGeometry.Carrier.ChartRegularity.radius_ne
#print axioms MigrationGeometry.Carrier.ChartRegularity.path_jets
#print axioms MigrationGeometry.Carrier.ChartRegularity.corrected_jets
