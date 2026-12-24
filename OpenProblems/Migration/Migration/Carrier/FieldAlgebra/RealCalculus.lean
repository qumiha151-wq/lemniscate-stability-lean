import Migration.Carrier.FieldAlgebra.RealFields

/-! # The positive square root and inversion by contractions of normalized spectra -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace FieldAlgebra

section
open MigrationGeometry.Density TimeFourier TimeSynthesis SpectralData
variable {N A B C K L M t q ξ η δ κ : ℝ} {k J j ℓ : ℕ} {σ a w : ℂ}
variable {d X Y : ℝ → ℝ}
variable {U V Z : ℝ → ℝ → ℂ} {F G H : ℝ → ℝ → ℝ}
variable {u v : Source} {x y z : Solution}
variable {i : Port} {s r : ℝ → MovingDensity.State}
open TimeAlgebra

open MovingSolver
variable {P Q : Plane}

def spectrum (k : ℕ) (N : ℝ) (P : Plane) (ξ q : ℝ) : ℂ :=
  ↑(envelope k N ξ) * P (ξ,q)

def unpack (k : ℕ) (N : ℝ) (P : Plane) : Field :=
  fun t q => (LowHeight.invert (spectrum k N P) t q).re

def Packed (k : ℕ) (N : ℝ) (F : Field) (P : Plane) : Prop :=
  Trace (spectrum k N P) (fun t q => ↑(F t q))

theorem Packed.read (h : Packed k N F P) : unpack k N P=F := by
  funext t q
  exact congrArg Complex.re (h.time t q)

theorem Packed.sub (h : Packed k N F P) (g : Packed k N G Q) : Packed k N (F-G) (P-Q) := by
  have z := h.add (g.scale (-1))
  change Trace (fun ξ q => spectrum k N (P-Q) ξ q) _
  simpa only [spectrum,BoundedContinuousFunction.sub_apply,Pi.sub_apply,
    mul_sub,Complex.ofReal_sub,neg_one_mul,← sub_eq_add_neg] using z

theorem Packed.le (h : Packed k N F P) (b : Size k N 0 A F) : ‖P‖≤A := by
  have r := b.pos
  obtain ⟨U,t,g⟩ := b
  rw [← h.unique t] at g
  refine (BoundedContinuousFunction.norm_le r).mpr fun ⟨ξ,q⟩ => ?_
  have m := g ξ q
  rw [spectrum,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (envelope_pos _ _ _),weight_zero,mul_comm A] at m
  exact le_of_mul_le_mul_left m (envelope_pos _ _ _)

theorem Size.pack (h : Size k N 0 A F) : ∃ P : Plane, Packed k N F P := by
  obtain ⟨U,t,g⟩ := h
  let b : ℝ × ℝ → ℂ := fun z => U z.1 z.2 / ↑(envelope k N z.1)
  have c : Continuous b := t.joint.div (Complex.continuous_ofReal.comp
    ((envelope_cont k N).comp continuous_fst)) (fun z => Complex.ofReal_ne_zero.mpr
      (envelope_pos _ _ _).ne')
  have w : ∀ z, ‖b z‖ ≤ A := by
    rintro ⟨ξ,q⟩
    simp only [b,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (envelope_pos k N ξ)]
    exact (div_le_iff₀ (envelope_pos _ _ _)).mpr (by simpa only [weight_zero] using g ξ q)
  let P : Plane := BoundedContinuousFunction.ofNormedAddCommGroup b c A w
  have e : spectrum k N P=U := by
    funext ξ q
    change ↑(envelope k N ξ) * (U ξ q / ↑(envelope k N ξ)) = U ξ q
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (envelope_pos _ _ _).ne')
  exact ⟨P,by unfold Packed; rw [e]; exact t⟩

end

/-! ## Taking a real inverse transform is contractive in the density norm -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis SpectralData
variable {N A B C K L M t q ξ η δ κ : ℝ} {k J j ℓ : ℕ} {σ a w : ℂ}
variable {d X Y : ℝ → ℝ}
variable {U V Z : ℝ → ℝ → ℂ} {F G H : ℝ → ℝ → ℝ}
variable {u v : Source} {x y z : Solution}
variable {i : Port} {s r : ℝ → MovingDensity.State}
open TimeAlgebra

open MovingSolver
variable (P Q : Plane)

theorem spectrum_cont (k : ℕ) (N : ℝ) :
    Continuous (Function.uncurry (spectrum k N P)) :=
  (Complex.continuous_ofReal.comp ((envelope_cont k N).comp continuous_fst)).mul P.continuous

theorem spectrum_bound (k : ℕ) (N ξ q : ℝ) :
    ‖spectrum k N P ξ q‖ ≤ ‖P‖*envelope k N ξ := by
  rw [spectrum,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (envelope_pos _ _ _),mul_comm]
  exact mul_le_mul_of_nonneg_right (P.norm_coe_le_norm _) (envelope_pos _ _ _).le

variable [v : Valid k N]

theorem spectrum_int (q : ℝ) : Integrable fun ξ => spectrum k N P ξ q :=
  ((envelope_integrable v.n (le_trans (by decide : 1≤2) v.a)).const_mul ‖P‖).mono'
    ((spectrum_cont P k N).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun ξ => spectrum_bound P k N ξ q)

theorem unpack_size : Size k N 0 ‖P‖ (unpack k N P) := by
  refine ⟨sym (spectrum k N P),⟨sym_cont (spectrum_cont P k N),?_,?_⟩,?_⟩
  · intro q
    have h := spectrum_int (k:=k) (N:=N) P q
    have j : Integrable (fun ξ => conj (spectrum k N P (-ξ) q)) :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp h.comp_neg
    exact (h.add j).const_mul _
  · exact fun t q => sym_value (spectrum_int P q) t
  intro ξ q
  rw [weight_zero,sym,norm_mul,norm_inv,Complex.norm_ofNat,inv_mul_le_iff₀ (by norm_num : (0:ℝ)<2)]
  refine (norm_add_le _ _).trans ?_
  rw [RCLike.norm_conj,two_mul]
  refine add_le_add (spectrum_bound P k N ξ q) ((spectrum_bound P k N (-ξ) q).trans ?_)
  simp [envelope,scale]

theorem unpack_sub : unpack k N (P-Q)=unpack k N P-unpack k N Q := by
  funext t q
  have w : (fun ξ => spectrum k N (P-Q) ξ q)=
      (fun ξ => spectrum k N P ξ q - spectrum k N Q ξ q) := by
    funext ξ
    rw [spectrum,spectrum,spectrum,BoundedContinuousFunction.sub_apply,mul_sub]
  simp only [unpack,LowHeight.invert,w,inverse_sub (spectrum_int P q) (spectrum_int Q q),
    Complex.sub_re,Pi.sub_apply]

theorem unpack_zero : unpack k N 0=0 := by
  simpa using unpack_sub (k:=k) (N:=N) 0 0

end

/-! ## A contraction principle stated entirely in terms of real fields -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis SpectralData
variable {N A B C K L M t q ξ η δ κ : ℝ} {k J j ℓ : ℕ} {σ a w : ℂ}
variable {d X Y : ℝ → ℝ}
variable {U V Z : ℝ → ℝ → ℂ} {F G H : ℝ → ℝ → ℝ}
variable {u v : Source} {x y z : Solution}
variable {i : Port} {s r : ℝ → MovingDensity.State}
open TimeAlgebra

variable [v : Valid k N]

/-- The only required estimates are at zero and on differences. In particular the
constructed fixed point has an actual jointly continuous Fourier density. -/
theorem fixed (f : Field → Field) (p : 0≤A) (h : Size k N 0 (A/2) (f 0))
    (b : ∀ {F G : Field} {D : ℝ}, Size k N 0 A F → Size k N 0 A G →
      Size k N 0 D (F-G) → Size k N 0 (D/2) (f F-f G)) :
    ∃ F : Field, Size k N 0 A F ∧ f F=F := by
  classical
  have m := (Size.zero k N 0).mono p
  have w : ∀ P : Plane, ∃ Q : Plane, ‖P‖≤A → Packed k N (f (unpack k N P)) Q := by
    intro P
    by_cases t : ‖P‖≤A
    · have i := (unpack_size (k:=k) (N:=N) P).mono t
      have j := b i m (i.sub m)
      obtain ⟨Q,e⟩ := (j.add h).pack
      exact ⟨Q,fun _ => by simpa only [sub_add_cancel] using e⟩
    exact ⟨0,fun i => (t i).elim⟩
  choose g a using w
  have z : ‖g 0‖≤A/2 := by
    have t := a 0 (by simpa using p)
    rw [unpack_zero] at t
    exact t.le h
  have l : ∀ P Q : Plane, ‖P‖≤A → ‖Q‖≤A → ‖g P-g Q‖≤1/2*‖P-Q‖ := by
    intro P Q i j
    have t := unpack_size (k:=k) (N:=N) (P-Q)
    rw [unpack_sub] at t
    rw [one_div,inv_mul_eq_div]
    exact ((a P i).sub (a Q j)).le (b ((unpack_size P).mono i) ((unpack_size Q).mono j) t)
  obtain ⟨P,⟨i,e⟩,_⟩ := RegularCorrection.fixed p z l
  have r := (a P i).read
  rw [e] at r
  exact ⟨_,(unpack_size P).mono i,r.symm⟩

end

/-! ## An inverse near the unit without a power-series expansion -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis SpectralData
variable {N A B C K L M t q ξ η δ κ : ℝ} {k J j ℓ : ℕ} {σ a w : ℂ}
variable {d X Y : ℝ → ℝ}
variable {U V Z : ℝ → ℝ → ℂ} {F G H : ℝ → ℝ → ℝ}
variable {u v : Source} {x y z : Solution}
variable {i : Port} {s r : ℝ → MovingDensity.State}
open TimeAlgebra

/-- Only the part vanishing at zero belongs to the Fourier algebra. -/
def recip (F : Field) : Field := fun t q => (1+F t q)⁻¹-1

variable [v : Valid k N]

theorem eval_factor (k : ℕ) (N : ℝ) [w : Valid k N] : 8*log N ≤ factor k N := by
  have l := log_nonneg (le_trans (by norm_num : (1:ℝ)≤2) w.n)
  exact (show 8*log N ≤ 16*log N by linarith).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ)≤2)))

theorem Size.point (h : Size k N 0 A F) (t q : ℝ) : |F t q| ≤ factor k N*A :=
  (h.eval t q).trans (by rw [mul_comm A]; exact mul_le_mul_of_nonneg_right (eval_factor k N) h.pos)

theorem Size.near (h : Size k N 0 A F) (b : factor k N*A ≤ 1/2) (t q : ℝ) :
    0 < 1+F t q := by
  linarith [(abs_le.mp (h.point t q)).1]

theorem Size.unit_mul (h : Size k N 0 A F) (g : Size k N ℓ B G) (j : ℓ≤2 := by decide) :
    Size k N ℓ ((1+factor k N*A)*B) ((1+F)*G) := by
  rw [add_mul,one_mul,add_mul,one_mul]
  exact g.add (h.mul g j)

theorem Size.reciprocal (h : Size k N 0 A F) (b : factor k N*A ≤ 1/2) :
    Size k N 0 (2*A) (recip F) := by
  let f := fun G : Field => -F-F*G
  have p := h.pos
  have o : Size k N 0 (2*A/2) (f 0) := by simpa [f] using h.neg
  have l : ∀ {G H : Field} {D : ℝ}, Size k N 0 (2*A) G → Size k N 0 (2*A) H →
      Size k N 0 D (G-H) → Size k N 0 (D/2) (f G-f H) := by
    intro G H D _ _ d
    rw [show f G-f H=-(F*(G-H)) by dsimp [f]; ring]
    exact (h.mul d).neg.mono ((mul_le_mul_of_nonneg_right b d.pos).trans_eq (by ring))
  obtain ⟨G,m,e⟩ := fixed f (by positivity) o l
  refine m.congr fun t q => ?_
  have r := congrFun (congrFun e t) q
  change -F t q - F t q * G t q = G t q at r
  have z : (1+F t q)*(1+G t q)=1 := by linarith
  rw [recip,inv_eq_of_mul_eq_one_right z]
  ring

end

/-! ## A quadratic fixed point selects the positive square root -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis SpectralData
variable {N A B C K L M t q ξ η δ κ : ℝ} {k J j ℓ : ℕ} {σ a w : ℂ}
variable {d X Y : ℝ → ℝ}
variable {U V Z : ℝ → ℝ → ℂ} {F G H : ℝ → ℝ → ℝ}
variable {u v : Source} {x y z : Solution}
variable {i : Port} {s r : ℝ → MovingDensity.State}
open TimeAlgebra

def root (F : Field) : Field := fun t q => √(1+2*F t q)-1

variable [v : Valid k N]

theorem Size.radicand (h : Size k N 0 A F) (b : factor k N*A ≤ 1/4) (t q : ℝ) :
    0 < 1+2*F t q := by
  linarith [(abs_le.mp (h.point t q)).1]

theorem Size.sqrt (h : Size k N 0 A F) (b : factor k N*A ≤ 1/4) :
    Size k N 0 (2*A) (root F) := by
  let f := fun G : Field => F - (1/2:ℝ) • (G*G)
  have p := h.pos
  have o : Size k N 0 (2*A/2) (f 0) := by simpa [f] using h
  have l : ∀ {G H : Field} {D : ℝ}, Size k N 0 (2*A) G → Size k N 0 (2*A) H →
      Size k N 0 D (G-H) → Size k N 0 (D/2) (f G-f H) := by
    intro G H D i j d
    have eq : f G-f H = -((1/2:ℝ) • ((G+H)*(G-H))) := by
      funext t q
      simp only [f,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [eq]
    apply (((i.add j).mul d).smul (1/2)).neg.mono
    rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith [mul_le_mul_of_nonneg_right b d.pos]
  obtain ⟨G,m,e⟩ := fixed f (by positivity) o l
  refine m.congr fun t q => ?_
  have r := congrFun (congrFun e t) q
  change F t q - (1/2:ℝ) * (G t q * G t q) = G t q at r
  have y : 0<1+G t q := m.near (by linarith) t q
  have z : 1+2*F t q=(1+G t q)^2 := by linarith
  rw [root,z,Real.sqrt_sq y.le]
  ring

end

/-! ## Uniform Lipschitz estimates for inversion and the square root -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis SpectralData
variable {N A B C K L M t q ξ η δ κ : ℝ} {k J j ℓ : ℕ} {σ a w : ℂ}
variable {d X Y : ℝ → ℝ}
variable {U V Z : ℝ → ℝ → ℂ} {F G H : ℝ → ℝ → ℝ}
variable {u v : Source} {x y z : Solution}
variable {i : Port} {s r : ℝ → MovingDensity.State}
open TimeAlgebra

variable [v : Valid k N]

theorem Size.divide (h : Size k N 0 A F) (b : factor k N*A ≤ 1/2)
    (g : Size k N ℓ B G) (j : ℓ≤2 := by decide) :
    Size k N ℓ (2*B) ((1+recip F)*G) :=
  ((h.reciprocal b).unit_mul g j).mono (mul_le_mul_of_nonneg_right (by linarith) g.pos)

theorem Size.recip_change (h : Size k N 0 A F) (g : Size k N 0 A G)
    (b : factor k N*A ≤ 1/2) (d : Size k N 0 B (F-G)) :
    Size k N 0 (4*B) (recip F-recip G) := by
  refine ((h.divide b (g.divide b d)).neg.mono (by linarith : 2*(2*B)≤4*B)).congr fun t q => ?_
  have y := (h.near b t q).ne'
  have z := (g.near b t q).ne'
  simp only [Pi.neg_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.one_apply,recip,
    add_sub_cancel]
  field_simp
  ring

theorem Size.root_change (h : Size k N 0 A F) (g : Size k N 0 A G)
    (b : factor k N*A ≤ 1/4) (d : Size k N 0 B (F-G)) :
    Size k N 0 (2*B) (root F-root G) := by
  let Z := (1/2:ℝ) • (root F+root G)
  have u : Size k N 0 (2*A) Z := by
    apply (((h.sqrt b).add (g.sqrt b)).smul (1/2)).mono
    rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith
  have c : factor k N*(2*A)≤1/2 := by linarith
  refine (u.divide c d).congr fun t q => ?_
  have e : F t q-G t q = (1+Z t q)*(root F t q-root G t q) := by
    simp only [Z,Pi.smul_apply,smul_eq_mul,Pi.add_apply,root]
    linarith [Real.sq_sqrt (h.radicand b t q).le,Real.sq_sqrt (g.radicand b t q).le]
  change (1+((1+Z t q)⁻¹-1))*(F t q-G t q)=root F t q-root G t q
  rw [add_sub_cancel,e,inv_mul_cancel_left₀ (u.near c t q).ne']

end

end FieldAlgebra

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.FieldAlgebra.Packed.read
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Packed.sub
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Packed.le
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Size.pack
#print axioms MigrationGeometry.Carrier.FieldAlgebra.spectrum_int
#print axioms MigrationGeometry.Carrier.FieldAlgebra.unpack_size
#print axioms MigrationGeometry.Carrier.FieldAlgebra.unpack_sub
#print axioms MigrationGeometry.Carrier.FieldAlgebra.unpack_zero
#print axioms MigrationGeometry.Carrier.FieldAlgebra.fixed
#print axioms MigrationGeometry.Carrier.FieldAlgebra.eval_factor
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Size.point
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Size.near
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Size.unit_mul
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Size.reciprocal
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Size.radicand
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Size.sqrt
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Size.divide
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Size.recip_change
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Size.root_change
