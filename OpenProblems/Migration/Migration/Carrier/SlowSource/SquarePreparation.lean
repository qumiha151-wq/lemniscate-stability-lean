import Migration.Carrier.SlowSource.PureMassInverse

/-! # Uniform preparation at the actual thickness for the squared slope in the regular correction -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace SlowSource

section
open LowHeight LowMass MovingSolver
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
variable (b : Setting k J N B c d l)
variable {j : SpectralData.Part}
variable {x : ℝ} {s : State} {L : ℝ}
variable {R₀ : (ℝ → ℂ) → ℝ → ℂ}
variable {F G₀ : ℝ → ℝ → ℝ} {H₀ : ℝ → ℝ → ℂ} {Y₀ : ℝ → ℝ → ℝ}
variable {x₀ y₀ : Solution} {s₁ s₂ : ℝ → State}

theorem trace_parity (h : Trace U H₀) (e : ∀ t, Parity σ (H₀ t)) (η : ℝ) :
    Parity σ (U η) := by
  have c (q : ℝ) : Continuous (fun ξ => U ξ q) :=
    h.joint.comp (continuous_id.prodMk continuous_const)
  constructor
  · intro q
    exact congrFun (inverse_injective (h.int (q+2*π)) (h.int q) (c _) (c _)
      (funext fun t => by rw [h.time,h.time,(e t).per q])) η
  intro q
  exact congrFun (inverse_injective (h.int (π-q)) ((h.int q).const_mul σ) (c _)
    ((c _).const_mul _) (funext fun t => by rw [inverse_scale,h.time,h.time,(e t).flip q])) η

theorem undamped (h : HeatFourier.Records k N 0 A F U) (n : 2≤N) (a : 1≤k) :
    Trace U (fun t q => ↑(F t q)) := by
  refine ⟨h.cont,h.integrable n a,fun t q => ?_⟩
  simpa [damp] using h.exact_at t q

theorem rate_identity (h : HeatFourier.Records k N 0 A F U)
    (g : HeatFourier.Records k N 0 B G₀ V)
    (z : ∀ t q, HasDerivAt (fun s => F s q) (G₀ t q) t) (n : 2≤N) (a : 2≤k) :
    shifted U = fun η q => V η q+1/2*U η q := by
  have i := undamped h n (by omega)
  have j := undamped g n (by omega)
  have w (q : ℝ) := scaled_int n a
    (show Continuous (fun ξ => U ξ q) from i.joint.comp (continuous_id.prodMk continuous_const))
    (fun η => h.bound η q)
  have r : Trace (shifted U) (fun t q => ↑(G₀ t q)+1/2*↑(F t q)) := by
    refine ⟨(frequency_cont.comp continuous_fst).mul i.joint,w,fun t q => ?_⟩
    have m := shifted_deriv (i.int q) (w q) t
    rw [show TimeFourier.inverse (fun ξ => U ξ q)=(fun r => (F r q:ℂ))
      from funext fun r => i.time r q] at m
    exact sub_eq_iff_eq_add.mp (m.unique (z t q).ofReal_comp)
  exact r.unique (j.add (i.scale (1/2)))

theorem rate_bound (h : HeatFourier.Records k N 0 A F U)
    (g : HeatFourier.Records k N 0 B G₀ V)
    (z : ∀ t q, HasDerivAt (fun s => F s q) (G₀ t q) t)
    (p : ∀ t, Parity 1 (fun q => ↑(F t q))) (n : 2≤N) (a : 2≤k) :
    Profile 1 (envelope k N) (A+B) (shifted U) := by
  have i := undamped h n (by omega)
  refine ⟨(frequency_cont.comp continuous_fst).mul i.joint,?_,?_⟩
  · intro η
    have r := trace_parity i p η
    constructor <;> intro q <;> simp only [shifted,r.per q,r.flip q,one_mul]
  intro η q
  rw [rate_identity h g z n a]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_div,norm_one,Complex.norm_ofNat]
  linarith [g.bound η q,h.bound η q,norm_nonneg (U η q)]

end

/-! ## Off-time extension of the prescribed odd heat slope and its squared mass -/

section
open LowHeight LowMass MovingSolver
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
variable (b : Setting k J N B c d l)
variable {j : SpectralData.Part}
variable {x : ℝ} {s : State} {L : ℝ}
variable {R₀ : (ℝ → ℂ) → ℝ → ℂ}
variable {F G₀ : ℝ → ℝ → ℝ} {H₀ : ℝ → ℝ → ℂ} {Y₀ : ℝ → ℝ → ℝ}
variable {x₀ y₀ : Solution} {s₁ s₂ : ℝ → State}
open TimeAlgebra.Square SlowHeat SlowHeat.Parameters
variable {b₀ : SlowHeat.Band} {e D₀ κ : ℝ}

theorem slope_sign (i : ℕ) (q : ℝ) :
    HeatFourier.Odd.slope i (q+2*π)=HeatFourier.Odd.slope i q ∧
    HeatFourier.Odd.slope i (π-q)= -HeatFourier.Odd.slope i q := by
  have m : mode i=↑(2*i+1:ℕ) := by simp [mode]
  have a : mode i*(q+2*π)=mode i*q+↑(2*i+1:ℕ)*(2*π) := by rw [m,mul_add]
  have z : mode i*(π-q)=π-mode i*q+↑i*(2*π) := by unfold mode; ring
  simp only [HeatFourier.Odd.slope,a,z,cos_add_nat_mul_two_pi,cos_pi_sub,mul_neg,and_self]

theorem heat_slope_sign (b₀ : SlowHeat.Band) (J : ℕ) (e D t q : ℝ) :
    TimeAlgebra.Square.Z b₀ J e D t (q+2*π) = TimeAlgebra.Square.Z b₀ J e D t q ∧
    TimeAlgebra.Square.Z b₀ J e D t (π-q) = -TimeAlgebra.Square.Z b₀ J e D t q := by
  simp only [TimeAlgebra.Square.Z,HeatFourier.Odd.field_sum,(slope_sign _ q).1,
    (slope_sign _ q).2,mul_neg,Finset.sum_neg_distrib]
  exact ⟨trivial,by ring⟩

theorem square_parity (b₀ : SlowHeat.Band) (J : ℕ) (e D t : ℝ) :
    Parity 1 (fun q => ↑(W b₀ J e D t q)) := by
  constructor <;> intro q <;> simp only [TimeAlgebra.Square.W,TimeAlgebra.Square.H,(heat_slope_sign b₀ J e D t q).1,
    (heat_slope_sign b₀ J e D t q).2,cos_add_two_pi,cos_pi_sub,mul_neg,neg_sq,one_mul]

theorem shifted_square (n : 16≤N) (m : b₀.m=count N) (a : admissible κ)
    (v : 2≤k) (w : k+1≤J) :
    ∃ U, Profile 1 (envelope k N) (64*TimeAlgebra.Square.price J k*N^(-(110/100:ℝ)))
      (shifted U) ∧ ∀ t q, invert U t q=↑(W b₀ J (base N κ) (peak N) t q) := by
  obtain ⟨A,A',U,V,g,x,y⟩ := TimeAlgebra.Square.at_scale n m a v w
  have d (t q : ℝ) : HasDerivAt (fun s => W b₀ J (base N κ) (peak N) s q)
      (Wt b₀ J (base N κ) (peak N) t q) t :=
    (TimeAlgebra.Square.derivative (by omega : 0<J) _ _ _ _ _).differentiableAt.hasDerivAt
  have h : 2≤N := by linarith
  exact ⟨U,(rate_bound x y d (square_parity _ _ _ _) h v).mono (base_env _ _) g,
    (undamped x h (by omega)).time⟩

end

/-! ## The actual heat-square forcing and a real solver at the same scale -/

section
open LowHeight LowMass MovingSolver
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
variable (b : Setting k J N B c d l)
variable {j : SpectralData.Part}
variable {x : ℝ} {s : State} {L : ℝ}
variable {R₀ : (ℝ → ℂ) → ℝ → ℂ}
variable {F G₀ : ℝ → ℝ → ℝ} {H₀ : ℝ → ℝ → ℂ} {Y₀ : ℝ → ℝ → ℝ}
variable {x₀ y₀ : Solution} {s₁ s₂ : ℝ → State}
open TimeAlgebra.Square SlowHeat SlowHeat.Parameters
variable {b₀ : SlowHeat.Band} {e D₀ κ : ℝ}

def squareData (B : SlowHeat.Band) (J : ℕ) (N κ : ℝ) :=
  TimeAlgebra.Square.W B J (base N κ) (peak N)

theorem square_past (B : SlowHeat.Band) (J : ℕ) (N κ q : ℝ) (h : t≤0) :
    squareData B J N κ t q =
      exp (-t/2) * (B.Z (base N κ) (peak N) t q ^ 2 -
        (B.limit (base N κ) (peak N)*cos q)^2) :=
  W_past B _ _ _ _ h

def Prepared (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (A : ℝ) : Prop :=
  ∃ (T : Source →L[ℝ] Solution) (x : Solution),
    ‖T‖≤A ∧ RealInverse k N d T ∧ ‖x‖≤A*N^(-(110/100:ℝ)) ∧ RealMass k N d F x

theorem scaled_preparation (p : 0≤B) (c : ℕ → ℝ) (a : 2≤k) (r : k+55≤J) :
    ∃ C : ℝ, 0<C ∧ ∃ j : ℕ, ∀ᶠ N : ℝ in atTop,
      ∀ {d : ℝ → ℝ} {l : ℝ}, SlowHeat.Parameters.Control J N B c d l →
      ∀ {κ : ℝ}, admissible κ → ∀ {b₀ : SlowHeat.Band}, b₀.m=count N →
      Prepared k N d (squareData b₀ J N κ) (C*Correction.loss j N) := by
  obtain ⟨A,i,x,y⟩ := moving_real_inverse p c a r
  obtain ⟨M,h,z,w⟩ := pure_inverse p c a r
  have v := TimeAlgebra.Square.price_pos J k
  have e : 0≤64*TimeAlgebra.Square.price J k := by positivity
  obtain ⟨C,q,j,g⟩ := (log_price i x).add ((log_price h z).mul (LogBound.const e))
  refine ⟨C,q,j,?_⟩
  filter_upwards [g,y,w,eventually_ge_atTop 16] with N price solver inv n
  intro d l control κ good B m
  obtain ⟨T,m₁,m₂⟩ := solver control
  obtain ⟨U,H,E⟩ := shifted_square n m good a (by omega : k+1≤J)
  have o : 0<N := by linarith
  have b : 1≤N := by linarith
  have t := Correction.loss_pos b z
  have u := Correction.loss_pos b x
  have j₀ : 0≤N^(-(110/100:ℝ)) := (Real.rpow_pos_of_pos o _).le
  obtain ⟨s,b₁,b₂⟩ := inv control (mul_nonneg e j₀) H E
  refine ⟨T,s,m₁.trans ((le_add_of_nonneg_right (by positivity)).trans price.2),m₂,?_,b₂⟩
  rw [←mul_assoc] at b₁
  exact b₁.trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_left (mul_nonneg i.le u.le)).trans price.2) j₀)

theorem actual_preparation (a : 2≤k) (r : k+55≤J) :
    ∃ C : ℝ, 0<C ∧ ∃ j : ℕ, ∀ᶠ N : ℝ in atTop,
      (∃ B : SlowHeat.Band, B.m=count N) ∧
      ∀ κ : ℝ, admissible κ → ∀ b₀ : SlowHeat.Band, b₀.m=count N →
        Prepared k N (SlowHeat.Parameters.thickness b₀ J N κ) (squareData b₀ J N κ)
          (C*Correction.loss j N) := by
  obtain ⟨B,p,c,v⟩ := controls J
  obtain ⟨C,h,j,w⟩ := scaled_preparation p.le c a r
  refine ⟨C,h,j,?_⟩
  filter_upwards [v,w] with N m y
  obtain ⟨D,i,_⟩ := m.2.1
  exact ⟨⟨D,i⟩,fun κ g b₀ z => y (m.2.2 κ g b₀ z).1 g z⟩

end

end SlowSource

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.SlowSource.trace_parity
#print axioms MigrationGeometry.Carrier.SlowSource.undamped
#print axioms MigrationGeometry.Carrier.SlowSource.rate_identity
#print axioms MigrationGeometry.Carrier.SlowSource.rate_bound
#print axioms MigrationGeometry.Carrier.SlowSource.slope_sign
#print axioms MigrationGeometry.Carrier.SlowSource.heat_slope_sign
#print axioms MigrationGeometry.Carrier.SlowSource.square_parity
#print axioms MigrationGeometry.Carrier.SlowSource.shifted_square
#print axioms MigrationGeometry.Carrier.SlowSource.square_past
#print axioms MigrationGeometry.Carrier.SlowSource.scaled_preparation
#print axioms MigrationGeometry.Carrier.SlowSource.actual_preparation
