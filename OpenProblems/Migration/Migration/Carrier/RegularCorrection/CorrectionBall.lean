import Migration.Carrier.SlowSource.SquarePreparation

/-! # Quantitative contraction and simultaneous recovery of the real corrected equations -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace RegularCorrection

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
open MovingSolver SlowSource SlowHeat.Parameters
variable {N A B K L M t q ξ η δ l κ : ℝ} {k J j ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X Y : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {F G : ℝ → ℝ → ℝ}
variable {u v : Source} {x y z : Solution} {s r : ℝ → State}
variable {T : Source →L[ℝ] Solution} {f g : Solution → Source}
variable {b₀ : SlowHeat.Band}

theorem fixed {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {H : E → E}
    (p : 0≤A) (m : ‖H 0‖≤A/2)
    (v : ∀ x y, ‖x‖≤A → ‖y‖≤A → ‖H x-H y‖≤(1/2)*‖x-y‖) :
    ∃! x : E, ‖x‖≤A ∧ H x=x := by
  let S := Metric.closedBall (0:E) A
  have mem {x : E} : x∈S ↔ ‖x‖≤A := by simp [S,Metric.mem_closedBall]
  have z : ‖(0:E)‖≤A := by simpa using p
  have maps : MapsTo H S S := by
    intro x h
    apply mem.mpr
    have i := mem.mp h
    have e := v x 0 i z
    rw [sub_zero] at e
    linarith [norm_sub_norm_le (H x) (H 0)]
  have c : ContractingWith (1/2) (maps.restrict H S S) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
    change dist (H x) (H y) ≤ ((1/2:NNReal):ℝ)*dist (x:E) y
    simpa [dist_eq_norm] using v x y (mem.mp x.property) (mem.mp y.property)
  obtain ⟨x,h,e,_,_⟩ := c.exists_fixedPoint' Metric.isClosed_closedBall.isComplete maps
    (x:=0) (mem.mpr z) (edist_ne_top 0 (H 0))
  refine ⟨x,⟨mem.mp h,e⟩,?_⟩
  rintro y ⟨b,r⟩
  have j := v y x b (mem.mp h)
  rw [r,e.eq] at j
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))

structure Bounds (A B K : ℝ) (f : Solution → Source) : Prop where
  origin : ‖f 0‖≤B
  change : ∀ x y, ‖x‖≤A → ‖y‖≤A → ‖f x-f y‖≤K*‖x-y‖

def step (T : Source →L[ℝ] Solution) (z : Solution) (f : Solution → Source) (x : Solution) :=
  T (f x)+z

theorem unique_solution (p : 0≤A) (v : Bounds A B K f) (t : ‖T‖≤L) (b : ‖z‖≤M)
    (m : L*B+M≤A/2) (i : L*K≤1/2) :
    ∃! x : Solution, ‖x‖≤A ∧ step T z f x=x := by
  have y := (norm_nonneg T).trans t
  apply fixed p
  · exact (norm_add_le _ _).trans ((add_le_add ((T.le_of_opNorm_le t _).trans
      (mul_le_mul_of_nonneg_left v.origin y)) b).trans m)
  intro x w g h
  rw [step,step,add_sub_add_right_eq_sub,←map_sub]
  apply (T.le_of_opNorm_le t _).trans
  apply (mul_le_mul_of_nonneg_left (v.change x w g h) y).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right i (norm_nonneg _)

end

/-! ## The comparison of the three small scales in the regular correction -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
open MovingSolver SlowSource SlowHeat.Parameters
variable {N A B K L M t q ξ η δ l κ : ℝ} {k J j ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X Y : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {F G : ℝ → ℝ → ℝ}
variable {u v : Source} {x y z : Solution} {s r : ℝ → State}
variable {T : Source →L[ℝ] Solution} {f g : Solution → Source}
variable {b₀ : SlowHeat.Band}

def gain (N κ : ℝ) := N^(-(κ/4))
def radius (N κ : ℝ) := base N κ * gain N κ
def initial (N κ : ℝ) := N^(-1-4*κ)
def variation (N κ : ℝ) := SlowHeat.Parameters.amplitude N κ + gain N κ
def fixedSize (N : ℝ) := N^(-(110/100:ℝ))

theorem gain_pos (p : 0<N) (κ : ℝ) : 0<gain N κ := Real.rpow_pos_of_pos p _
theorem radius_pos (p : 0<N) (κ : ℝ) : 0<radius N κ :=
  mul_pos (base_pos p κ) (gain_pos p κ)

theorem ball_formula (p : 0<N) (κ : ℝ) :
    radius N κ = base N κ*(SlowHeat.Parameters.amplitude N κ)^(1/4:ℝ) := by
  rw [radius,SlowHeat.Parameters.amplitude,gain,←Real.rpow_mul p.le]
  ring_nf

theorem initial_formula (p : 0<N) (κ : ℝ) :
    initial N κ = (SlowHeat.Parameters.amplitude N κ)^4/N := by
  rw [initial,SlowHeat.Parameters.amplitude,←Real.rpow_mul_natCast p.le,div_eq_mul_inv,
    ←Real.rpow_neg_one N,←Real.rpow_add p]
  congr 1
  push_cast
  ring

theorem initial_split (p : 0<N) (κ : ℝ) :
    initial N κ = radius N κ*gain N κ := by
  rw [initial,radius,base,gain,←Real.rpow_add p,←Real.rpow_add p]
  congr 1
  ring

theorem fixed_le (n : 1≤N) (v : admissible κ) : fixedSize N ≤ initial N κ :=
  Real.rpow_le_rpow_of_exponent_le n (by linarith [v.2])

theorem variation_le (n : 1≤N) (a : 0≤κ) : variation N κ ≤ 2*gain N κ := by
  rw [variation,two_mul]
  exact add_le_add_left (Real.rpow_le_rpow_of_exponent_le n (show -κ≤ -(κ/4) by linarith)) _

structure Room (N κ A B : ℝ) : Prop where
  pos : 0≤A
  other : 0≤B
  start : A*(B*initial N κ)+A*fixedSize N≤radius N κ/2
  lip : A*(B*variation N κ)≤1/2

theorem room_of_gain (n : 1≤N) (v : admissible κ) (h : 0≤A) (i : 0≤B)
    (m : 4*A*(1+B)*gain N κ ≤ 1) : Room N κ A B := by
  have p := zero_lt_one.trans_le n
  have e := gain_pos p κ
  refine ⟨h,i,?_,?_⟩
  · apply (add_le_add_right (mul_le_mul_of_nonneg_left (fixed_le n v) h) _).trans
    rw [initial_split p]
    have z := radius_pos p κ
    nlinarith only [mul_le_mul_of_nonneg_right m z.le,z]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (variation_le n v.1) i) h).trans
  nlinarith only [m,mul_nonneg h e.le]

theorem room (x : LogBound X) (y : LogBound Y) (p : 0<κ) (v : admissible κ) :
    ∀ᶠ N in atTop, Room N κ (X N) (Y N) := by
  have z := ((LogBound.const (by norm_num : (0:ℝ)≤4)).mul x).mul
    ((LogBound.const zero_le_one).add y)
  obtain ⟨_,_,_,a⟩ := x
  obtain ⟨_,_,_,b⟩ := y
  filter_upwards [a,b,eventually_ge_atTop (1:ℝ),
    z.absorb (show -(κ/4)<0 by linarith)] with N i j n h
  rw [Real.rpow_zero] at h
  exact room_of_gain n v i.1 j.1 h

end

/-! ## Simultaneous recovery of the state, its reality, and the equation at the fixed point -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
open MovingSolver SlowSource SlowHeat.Parameters
variable {N A B K L M t q ξ η δ l κ : ℝ} {k J j ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X Y : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {F G : ℝ → ℝ → ℝ}
variable {u v : Source} {x y z : Solution} {s r : ℝ → State}
variable {T : Source →L[ℝ] Solution} {f g : Solution → Source}
variable {b₀ : SlowHeat.Band}

theorem reality_add (h : RealOutput x s) (i : RealOutput y r) : RealOutput (x+y) (s+r) := by
  refine ⟨by rw [map_add,h.1,i.1],fun t j q => ?_⟩
  rw [read_add,map_add,h.2,i.2]

def Satisfies (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (f : Solution → Source) (x : Solution) : Prop :=
  ∃ s : ℝ → State, RealOutput x s ∧ Records k N d x s ∧
    let R := fun i => realField (force (envelope k N) d (f x) i)
    Equation d s (R .G) (R .J) (fun t q => R .P t q + ↑(F t q))

theorem recover (n : 2≤N) (a : 2≤k) (h : RealInverse k N d T)
    (v : RealMass k N d F z) (e : step T z f x=x) :
    Satisfies k N d F f x := by
  obtain ⟨s,b,m,g⟩ := h (f x)
  obtain ⟨r,w,p,j⟩ := v
  have d₀ := reality_add b w
  have d₁ := record_add n a m p
  rw [step] at e
  rw [e] at d₀ d₁
  refine ⟨s+r,d₀,d₁,?_⟩
  have z₀ : (fun _ _ : ℝ => (0:ℂ))=0 := rfl
  have h₀ := equation_add g j
  rw [z₀,add_zero,add_zero] at h₀
  exact h₀

def CanCorrect (k : ℕ) (N κ : ℝ) (d : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ f : Solution → Source, Bounds (radius N κ) (B*initial N κ) (B*variation N κ) f →
    ∃ x : Solution, ‖x‖≤radius N κ ∧ Satisfies k N d F f x

theorem solve (n : 2≤N) (a : 2≤k) (v : Room N κ A B) (h : Prepared k N d F A) :
    CanCorrect k N κ d F B := by
  obtain ⟨T,z,t,i,w,g⟩ := h
  intro f j
  obtain ⟨x,⟨p,e⟩,_⟩ := unique_solution (radius_pos (by linarith : 0<N) κ).le j t w v.start v.lip
  exact ⟨x,p,recover n a i g e⟩

theorem correction_at_scale (a : 2≤k) (r : k+55≤J)
    (p : 0<κ) (v : admissible κ) (b : LogBound X) :
    ∀ᶠ N : ℝ in atTop, (∃ B : SlowHeat.Band, B.m=count N) ∧
    ∀ B : SlowHeat.Band, B.m=count N →
      CanCorrect k N κ (SlowHeat.Parameters.thickness B J N κ)
        (squareData B J N κ) (X N) := by
  obtain ⟨C,h,j,e⟩ := actual_preparation a r
  filter_upwards [e,room (log_price h j) b p v,eventually_ge_atTop 2] with N i m n
  exact ⟨i.1,fun B g => solve n a m (i.2 κ v B g)⟩

end

end RegularCorrection

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.RegularCorrection.fixed
#print axioms MigrationGeometry.Carrier.RegularCorrection.unique_solution
#print axioms MigrationGeometry.Carrier.RegularCorrection.ball_formula
#print axioms MigrationGeometry.Carrier.RegularCorrection.initial_formula
#print axioms MigrationGeometry.Carrier.RegularCorrection.initial_split
#print axioms MigrationGeometry.Carrier.RegularCorrection.fixed_le
#print axioms MigrationGeometry.Carrier.RegularCorrection.variation_le
#print axioms MigrationGeometry.Carrier.RegularCorrection.room
#print axioms MigrationGeometry.Carrier.RegularCorrection.reality_add
#print axioms MigrationGeometry.Carrier.RegularCorrection.recover
#print axioms MigrationGeometry.Carrier.RegularCorrection.solve
#print axioms MigrationGeometry.Carrier.RegularCorrection.correction_at_scale
