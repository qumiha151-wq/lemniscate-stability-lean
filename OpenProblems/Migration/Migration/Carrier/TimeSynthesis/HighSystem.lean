import Migration.Carrier.TimeSynthesis.CommonIntegral

/-! # Physical high-frequency inverse with a signed error in exactly two data slots -/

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
variable {F : ℝ → State} {Z : ℝ → Data}

def fixedRow (δ : ℝ) (i : Row) (q : ℝ) : State →L[ℂ] ℂ :=
  (readData i q).comp (pencil δ ((δ:ℂ)^2) 0 0)

theorem fixed_g (s : State) (δ q : ℝ) :
    fixedRow δ .G q s = s.val .zq q + s.val .y q - 2*δ*s.val .r q := by
  change rows δ ((δ:ℂ)^2) 0 0 s .G q = _
  rw [rowG,zero_add,one_mul]

theorem fixed_j (s : State) (δ q : ℝ) :
    fixedRow δ .J q s = wm δ q*(s.val .bq q + 2*(co q*s.val .r q)) - s.val .current q := by
  change rows δ ((δ:ℂ)^2) 0 0 s .J q = _
  rw [rowJ,angular_weight,wm]

theorem integrated_g (h : Integrable F) (e : ∀ η, system δ (frequency η) (F η)=Z η)
    (i : Integrable (fun η => frequency η*(F η).val .y q)) (t : ℝ) :
    (sumSpace F t).val .zq q + (sumSpace F t).val .y q - 2*δ*(sumSpace F t).val .r q +
      TimeFourier.inverse (fun η => frequency η*(F η).val .y q) t =
      TimeFourier.inverse (fun η => (Z η).val .G q) t := by
  rw [←fixed_g,sum_read h,←inverse_add ((fixedRow δ .G q).integrable_comp h) i]
  refine congrArg (fun u => TimeFourier.inverse u t) (funext fun η => ?_)
  rw [fixed_g,eqG (e η)]
  ring

theorem integrated_j (h : Integrable F) (e : ∀ η, system δ (frequency η) (F η)=Z η)
    (t q : ℝ) :
    wm δ q*((sumSpace F t).val .bq q + 2*(co q*(sumSpace F t).val .r q)) -
      (sumSpace F t).val .current q = TimeFourier.inverse (fun η => (Z η).val .J q) t := by
  rw [←fixed_j,sum_read h]
  exact congrArg (fun u => TimeFourier.inverse u t) (funext fun η =>
    congrArg (fun u : Data => u.val .J q) (e η))

theorem integrated_p (h : Integrable F) (e : ∀ η, system δ (frequency η) (F η)=Z η)
    (a : ∀ η, Params δ (frequency η)) (t q : ℝ) :
    (sumSpace F t).val .source q =
      TimeFourier.inverse (fun η => frequency η*(wm δ q*(F η).val .b q +
        2*((δ:ℂ)*(co q*(F η).val .z q))+(Z η).val .P q)) t := by
  rw [slot_sum h]
  refine congrArg (fun u => TimeFourier.inverse u t) (funext fun η => ?_)
  rw [eqP (a η) (e η)]
  ring

end

/-! ## The three identities for the moving family at each time -/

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
variable {F : ℝ → State} {Z : ℝ → Data}

theorem Slices.value (h : Slices N A S X G) (r : δ ∈ Icc (lower N) (upper N)) (η q : ℝ) :
    ‖G η q δ‖ ≤ A*X η := by
  have z := (h.bound η q δ r).bound 0
  simpa only [iteratedDeriv_zero,localize,exp_zero,mul_one,major,Nat.factorial_zero,
    Nat.cast_one,pow_zero,one_mul] using z

theorem Slices.slice_int (h : Slices N A S X G) (r : δ ∈ Icc (lower N) (upper N))
    (a : Integrable X) (q : ℝ) : Integrable (fun η => G η q δ) :=
  (a.const_mul A).mono' (h.cont_at q δ r).aestronglyMeasurable
    (Eventually.of_forall fun η => h.value r η q)

def loadAt (D : ℝ → Split) (i : Row) (η q δ : ℝ) := ((D η).load δ).val i q

theorem high_dom (p : 0≤K) (k : ℕ) (N : ℝ) :
    ∀ η, K*high N (envelope k N) η ≤ K*envelope k N η := by
  intro η
  exact mul_le_mul_of_nonneg_left (high_le (envelope_pos _ _ _).le) p

theorem Lines.rows (h : Lines D (fun η => K*high N (envelope k N) η)) (p : 0≤K)
    (b : Thin N w) (v : Parameters.Control J N B c d l) (n : 2≤N) (a : 2≤k) (t q : ℝ) :
    let s := bundle all D d t
    s.val .zq q+s.val .y q-2*d t*s.val .r q + realize d (incoming (fullSlot D .y)) t q =
        realize d (loadAt D .G) t q ∧
    wm (d t) q*(s.val .bq q+2*(co q*s.val .r q))-s.val .current q =
        realize d (loadAt D .J) t q ∧
    s.val .source q = realize d (incoming (totalMass D)) t q := by
  have m (η : ℝ) := (b.on_line η).params (x:=d t) (v.range t)
  have u := (h.integrals (high_dom p k N) b (v.range t) n a).1
  have y := (h.unweighted p b).1.weighted_input.slice_int (v.range t)
    (TimeAlgebra.weight_integrable n a le_rfl) q
  have e (η : ℝ) := (m η).right ((D η).load (d t))
  exact ⟨integrated_g u e y t,integrated_j u e t q,integrated_p u e m t q⟩

end

/-! ## Including the applied mass in the physical linear combination -/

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

def bare (δ : ℝ) (s : State) (q : ℝ) :=
  wm δ q*s.val .b q+2*((δ:ℂ)*(co q*s.val .z q))

def readMass (δ q : ℝ) : State →L[ℂ] ℂ :=
  wm δ q • readState .b q + (2:ℂ) • ((δ:ℂ) • (co q • readState .z q))

theorem Lines.mass_int (h : Lines D X) (p : ∀ η, X η ≤ K*envelope k N η)
    (e : 0<δ) (n : 2≤N) (a : 1≤k) (q : ℝ) :
    Integrable (fun η => loadAt D .P η q δ) := by
  have y : Continuous (fun η => loadAt D .P η q δ) :=
    (readData .P q).continuous.comp (h.full_data δ)
  apply ((envelope_integrable n a).const_mul (K*R δ q)).mono' y.aestronglyMeasurable
  refine Eventually.of_forall fun η => ?_
  have f := (data_full (h.five η) e).mono e (μ_pos η) (p η)
  apply (f.row .P q).trans_eq
  rw [W]
  ring

theorem Lines.mass_readout (h : Lines D X) (p : ∀ η, X η ≤ K*envelope k N η)
    (b : Thin N w) (v : Parameters.Control J N B c d l) (n : 2≤N) (a : 2≤k) (t q : ℝ) :
    realize d (totalMass D) t q =
      bare (d t) (bundle all D d t) q + realize d (loadAt D .P) t q := by
  have x := (h.integrals p b (v.range t) n a).1
  have i := h.mass_int p ((log_range v (zero_lt_one.trans_le b.one)).2.2 t) n (by omega) q
  have j := (readMass (d t) q).integrable_comp x
  have y := inverse_add j i t
  rw [←sum_read x] at y
  exact y

structure Equation (d : ℝ → ℝ) (s : ℝ → State) (G J P : ℝ → ℝ → ℂ) : Prop where
  first : ∀ t q, HasDerivAt (fun u => (s u).val .y q)
    (G t q-fixedRow (d t) .G q (s t)-1/2*(s t).val .y q) t
  middle : ∀ t q, wm (d t) q*((s t).val .bq q+2*(co q*(s t).val .r q)) =
    (s t).val .current q+J t q
  last : ∀ t q, let H := fun u => bare (d u) (s u) q+P u q
    HasDerivAt H ((s t).val .source q-1/2*H t) t

end

/-! ## The high-frequency approximate inverse satisfies all three equations with explicit data errors -/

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

theorem Lines.high_equation (h : Lines D (fun η => K*high N (envelope k N) η)) (p : 0≤K)
    (b : Thin N w) (v : Parameters.Control J N B c d l) (n : 2≤N) (a : 2≤k)
    (r : k+48≤J) :
    Equation d (bundle all D d)
      (fun t q => realize d (loadAt D .G) t q + defect d l (fullSlot D .y) t q)
      (realize d (loadAt D .J))
      (fun t q => realize d (loadAt D .P) t q - R (d t) q*realize d (massError N D d l) t q) := by
  have e := h.rows p b v n a
  have i := high_dom p k N
  constructor
  · intro t q
    have y := (h.high_time p b n r v a t q).1
    have g := (e t q).1
    rw [←fixed_g] at g
    have j : (fun u => (bundle all D d u).val .y q) =
        fun u => realize d (fullSlot D .y) u q :=
      funext fun u => h.full_bundle i b v n a .y u q
    rw [j,h.full_bundle i b v n a .y t q,←g]
    convert y using 1
    ring
  · intro t q
    rw [← (e t q).2.1]
    ring
  intro t q
  dsimp only
  have m := h.exact_mass p b n r v a t q
  simp only [fun u => h.mass_readout i b v n a u q,add_sub_assoc,←(e t q).2.2] at m
  exact m

end

/-! ## The original differential form, including the zero of the sine and both ends -/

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

theorem flux_deriv (s : State) (q : ℝ) :
    HasDerivAt (fun x => si x^2*(s.val .b x-s.val .b 0))
      (si q^2*(s.val .bq q+2*(co q*s.val .r q))) q := by
  have d : HasDerivAt si (co q) q := (Real.hasDerivAt_sin q).ofReal_comp
  have e := (d.pow 2).mul ((db s q).sub_const (s.val .b 0))
  have z : (2:ℂ)*si q*co q*(s.val .b q-s.val .b 0)+si q^2*s.val .bq q =
      si q^2*(s.val .bq q+2*(co q*s.val .r q)) := by
    rw [state_trace s q]
    ring
  rw [←z]
  simpa only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.mul_def] using e

theorem Equation.flux {y : ℝ → State} {g j p : ℝ → ℝ → ℂ} (h : Equation d y g j p)
    (b : Thin N w) (v : Parameters.Control J N B c d l) (t q : ℝ) :
    HasDerivAt (fun x => si x^2*((y t).val .b x-(y t).val .b 0))
      (si q^2/wm (d t) q*((y t).val .current q+j t q)) q := by
  rw [←h.middle t q,←mul_assoc,div_mul_cancel₀ _ ((b.params (v.range t)).mass_ne q)]
  exact flux_deriv _ _

theorem both_ends (s : State) (i : Slot) (e : i.sign = -1) :
    s.val i (π/2) = 0 ∧ s.val i (-(π/2)) = 0 := by
  have a := (symmetry_state s i).flip (π/2)
  have b := (symmetry_state s i).flip (-(π/2))
  rw [show π-π/2=π/2 by ring,e,neg_one_mul] at a
  rw [show π- -(π/2)= -(π/2)+2*π by ring,(symmetry_state s i).per _,e,neg_one_mul] at b
  exact ⟨by linear_combination a/2,by linear_combination b/2⟩

theorem physical_ends (s : State) (q : ℝ) (h : q=π/2 ∨ q= -(π/2)) :
    s.val .z q=0 ∧ s.val .current q=0 ∧ s.val .bq q=0 := by
  obtain ⟨a,b⟩ := both_ends s .z rfl
  obtain ⟨c,d⟩ := both_ends s .current rfl
  obtain ⟨e,f⟩ := both_ends s .bq rfl
  rcases h with rfl | rfl
  · exact ⟨a,c,e⟩
  exact ⟨b,d,f⟩

end

end TimeSynthesis

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TimeSynthesis.integrated_g
#print axioms MigrationGeometry.Carrier.TimeSynthesis.integrated_j
#print axioms MigrationGeometry.Carrier.TimeSynthesis.integrated_p
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Slices.slice_int
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Lines.rows
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Lines.mass_int
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Lines.mass_readout
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Lines.high_equation
#print axioms MigrationGeometry.Carrier.TimeSynthesis.flux_deriv
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Equation.flux
#print axioms MigrationGeometry.Carrier.TimeSynthesis.physical_ends
