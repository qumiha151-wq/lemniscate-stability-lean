import PhaseHullFlow.PhaseDirection

/-! # Strict support comparison for the actual physical phase -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace MigrationGeometry.PhaseHulls

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

theorem pair_along (A B : ℝ) (i : Sq P q) (u : Sq P f) (v : Sq P g) :
    pair P q (along A B f g)=dot A B (pair P q f) (pair P q g) := by
  unfold pair along dot
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add ((i.prod u).const_mul _) ((i.prod v).const_mul _)]
  apply intervalIntegral.integral_congr
  intro x _
  ring

theorem project_path (p : 0<P) (h : A^2+B^2=1) (clock : Clock a b G D N)
    (i : Time.Path P a b G N X V) (j : Time.Path P a b G N Y W) :
    Time.Path P a b G (fun t => 2*N t) (projected A B X Y) (projected A B V W) := by
  refine ⟨fun t z => along_ac _ _ (i.spatial _ z) (j.spatial _ z),?_,?_,
    fun t z => along_sq _ _ (i.speed _ z) (j.speed _ z),?_⟩
  · intro t z
    unfold projected along
    rw [i.loop _ z,j.loop _ z]
  · intro s z t r
    have u := Sq.of_cont ((i.spatial _ r).fun_sub (i.spatial _ z)).continuousOn
    have v := Sq.of_cont ((j.spatial _ r).fun_sub (j.spatial _ z)).continuousOn
    have e : (fun x => projected A B X Y t x-projected A B X Y s x)=
        along A B (fun x => X t x-X s x) (fun x => Y t x-Y s x) := by
      ext;unfold projected along dot;ring
    rw [e,←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (along_norm p h u v).trans (by linarith only [i.move s z t r,j.move s z t r])
  intro s z f w
  rw [projected,pair_along A B w (i.speed _ z) (j.speed _ z)]
  apply (((i.weak s z f w).const_mul A).fun_add ((j.weak s z f w).const_mul B)).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds (clock.good z).1 (clock.good z).2] with t r
  exact pair_along A B w (Sq.of_cont (i.spatial _ r).continuousOn)
    (Sq.of_cont (j.spatial _ r).continuousOn)

end

/-! ## Bounds on the projected positions from the annular speed bounds -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

theorem along_tangent (z : Slice P) (h : A^2+B^2=1) (x : ℝ) :
    |along A B (z.tangent z.x) (z.tangent z.y) x| ≤ 1/z.u x^2 := by
  rw [←rad_tangent z x,←Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (unit_dot h _ _)

theorem project_slope (m : Motion a b β G D N Z X Y)
    (A B : ℝ) (j : t∈G) :
    ∀ᵐ x,x∈uIoc 0 P → deriv (projected A B X Y t) x = projected A B (TX Z) (TY Z) t x := by
  have c := Ioo_subset_Icc_self (m.clock.good j)
  filter_upwards [m.tx t j,m.ty t j,(m.first.spatial t c).ae_differentiableAt,
    (m.second.spatial t c).ae_differentiableAt] with s p q u v e
  have r := uIoc_subset_uIcc e
  unfold projected
  rw [along_deriv A B (u r) (v r),p e,q e]
  rfl

theorem norm_cap (p : 0<P) (i : Sq P f) (h : ∀ s∈Icc 0 P,|f s|≤d) : normSq P f≤P*d^2 := by
  apply le_trans (b:=∫ _ in (0:ℝ)..P,d^2)
  · apply intervalIntegral.integral_mono_on p.le i.2 intervalIntegrable_const
    intro s w
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h _ w) 2
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem project_bounds (m : Motion a b β G D N Z X Y) (r : Regular a b G D Z X Y)
    (e : Annulus G Z c d) (h : A^2+B^2=1) :
    ∃ M, 0<M ∧ ∀ t∈G,∀ s∈Icc 0 P, |projected A B X Y t s|≤M := by
  have p := (Z 0).period
  have j : (0:ℝ)∈Icc 0 P := left_mem_Icc.mpr p.le
  have w : ContinuousOn (fun t => projected A B X Y t 0) (Icc a b) :=
    (continuousOn_const.mul (r.x _ j)).add (continuousOn_const.mul (r.y _ j))
  obtain ⟨B₀,b₀⟩ := isCompact_Icc.exists_bound_of_continuousOn w
  refine ⟨1+|B₀|+|P*d|,by positivity,?_⟩
  intro t l s q
  have i := Ioo_subset_Icc_self (m.clock.good l)
  have y : Sq P (projected A B (TX Z) (TY Z) t) := Sq.of_cont
    (along_ac _ _ (tangent_ac _ (Z t).ax) (tangent_ac _ (Z t).ay)).continuousOn
  have z := norm_cap p y (d:=d) (fun u f => (along_tangent (Z t) h u).trans (e.bounds t l u f).2)
  have a₀ := (project_path p h m.clock m.first m.second).spatial _ i
  have H := (span_square p a₀ (project_slope m A B l) y j q).trans
    (mul_le_mul_of_nonneg_left z p.le)
  have I : |projected A B X Y t s-projected A B X Y t 0|≤|P*d| := by
    rw [←sq_le_sq]
    nlinarith only [H]
  have C := b₀ t i
  rw [Real.norm_eq_abs] at C
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp I).1,(abs_le.mp I).2,
    (abs_le.mp C).1,(abs_le.mp C).2,le_abs_self B₀]

end

/-! ## The scalar law for a trajectory supplied by phase realization -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

theorem projection_law (m : Motion a b β G D N Z X Y) (r : Regular a b G D Z X Y)
    (e : Annulus G Z c d) (l : Admissible G D Z 1 K)
    (i₁ : ∀ t∈G,normSq P ((Z t).velocity β (Z t).x)≤D t)
    (i₂ : ∀ t∈G,normSq P ((Z t).velocity β (Z t).y)≤D t)
    (h : A^2+B^2=1) :
    ∃ M, Law P a b M (3*β) (d^2)⁻¹ G (fun t => 2*D t) (fun t => 2*N t)
      (projected A B X Y) (projected A B (TX Z) (TY Z))
      (projected A B (speedX β Z) (speedY β Z)) (fun t => fieldW (Z t)) := by
  have p := (Z 0).period
  have m₀ := m.coeff
  have d₀ : 0<d := by
    obtain ⟨x,u,v⟩ := exists_between m.clock.span
    obtain ⟨y,w,s⟩ := exists_between v
    obtain ⟨t,g,_⟩ := m.clock.pick ⟨u,v⟩ ⟨u.trans w,s⟩ w
    have i := e.bounds t g 0 ⟨le_rfl,p.le⟩
    exact e.pos.trans_le (i.1.trans i.2)
  obtain ⟨B₀,b₀,q⟩ := project_bounds m r e h
  let L := 1+B₀+P*B₀^2
  have u : 1≤L := by unfold L;linarith only [b₀,mul_nonneg p.le (sq_nonneg B₀)]
  have v : B₀≤L := by unfold L;linarith only [mul_nonneg p.le (sq_nonneg B₀)]
  have w := clock_scale m.clock (L:=2) (by norm_num)
  have H := project_path p h m.clock m.first m.second
  have o (t) : 2*D t≤L*(2*D t) :=
    le_mul_of_one_le_left (zero_le_one.trans (w.pos t)) u
  refine ⟨L,⟨p,u,w,H,fun t j => project_slope m A B j,?_,?_,?_,?_⟩,
    by positivity,by positivity,fun t g s y => (q t g s y).trans v,?_,?_,?_,?_,?_⟩
  · exact fun t _ => along_ac _ _ (tangent_ac _ (Z t).ax) (tangent_ac _ (Z t).ay)
  · intro t _
    simp only [projected,along,TX,TY,Slice.tangent,(Z t).loopX,(Z t).loopY,(Z t).loopU]
  · intro t j
    have c := tangent_test p h (tangent_ac _ (Z t).ax) (tangent_ac _ (Z t).ay)
      (r.dx t j) (r.dy t j)
    exact ⟨c.1,c.2.trans (o t)⟩
  · intro t j
    have y := Sq.of_cont (H.spatial t (Ioo_subset_Icc_self (w.good j))).continuousOn
    exact (norm_cap p y (q t j)).trans (le_trans (show P*B₀^2≤L by unfold L;linarith)
      (le_mul_of_one_le_right (zero_le_one.trans u) (w.pos t)))
  · exact fun t _ => slope_active (Z t) h
  · intro t j
    exact (along_norm p h (m.first.speed t j) (m.second.speed t j)).trans
      (le_trans (by linarith only [i₁ t j,i₂ t j]) (o t))
  · exact fun t j s y => stress_floor d₀ (e.bounds t j s y).2
  · intro t j
    have g := stress_test (l.first t j) (l.second t j)
    exact ⟨⟨ac_pow (Z t).au.1 4,g.1.2⟩,by unfold fieldW;rw [(Z t).loopU],g.2.trans (o t)⟩
  exact fun t _ => projected_equation (Z t) _ _ _

end

/-! ## Strict comparison on the full set of regular physical times -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

def peak (P : ℝ) (f : ℝ → ℝ) := sSup (f '' Icc 0 P)

theorem peak_max (p : 0<P) (j : ContinuousOn f (uIcc 0 P)) :
    ∃ x∈Icc 0 P, f x=peak P f ∧ ∀ y∈Icc 0 P,f y≤peak P f := by
  rw [uIcc_of_le p.le] at j
  obtain ⟨x,h,v⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr p.le) j
  have y : IsGreatest (f '' Icc 0 P) (f x) := ⟨mem_image_of_mem f h,by
    rintro _ ⟨z,l,rfl⟩;exact v l⟩
  exact ⟨x,h,y.csSup_eq.symm,fun _ r => (v r).trans y.csSup_eq.ge⟩

theorem peak_strict (i : Law P a b M β c G D N X U V W) :
    StrictMonoOn (fun t => peak P (X t)) G := by
  intro s j t l r
  obtain ⟨x,h,v,_⟩ := peak_max i.pos (i.toStrip.xac j).continuousOn
  obtain ⟨_,_,_,b⟩ := peak_max i.pos (i.toStrip.xac l).continuousOn
  change peak P (X s)<peak P (X t)
  rw [←v]
  exact i.strict j l r b x h

theorem regular_strict (i : PhysicalPhase ps P K H τ m₁ ρ X Y W₁ W₂ Z) (h : A^2+B^2=1) :
    StrictMonoOn (fun t => peak P (projected A B (physical ρ X) (physical ρ Y) t))
      (days 0 T K H τ m₁ ρ X Y Z) := by
  intro s j t l r
  obtain ⟨a,u,v⟩ := exists_between j.1.1
  obtain ⟨b,w,x⟩ := exists_between l.1.2
  have m := i.on_interval ⟨u,v.trans j.1.2⟩ ⟨l.1.1.trans w,x⟩ (v.trans (r.trans w))
  have g (t) (e : t∈days a b K H τ m₁ ρ X Y Z) : PhysicalRow K H τ m₁ ρ X Y t (Z t) := e.2
  obtain ⟨_,z⟩ := projection_law m.motion m.tests m.annulus m.length
    (fun t e => le_of_mul_le_mul_left ((g t e).law.first.control.trans (g t e).cost) (g t e).pos)
    (fun t e => le_of_mul_le_mul_left ((g t e).law.second.control.trans (g t e).cost) (g t e).pos) h
  exact peak_strict z (show s∈days a b K H τ m₁ ρ X Y Z from ⟨⟨v,r.trans w⟩,j.2⟩)
    ⟨⟨v.trans r,w⟩,l.2⟩ r

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.project_path
#print axioms MigrationGeometry.PhaseHulls.project_slope
#print axioms MigrationGeometry.PhaseHulls.project_bounds
#print axioms MigrationGeometry.PhaseHulls.projection_law
#print axioms MigrationGeometry.PhaseHulls.peak_max
#print axioms MigrationGeometry.PhaseHulls.peak_strict
#print axioms MigrationGeometry.PhaseHulls.regular_strict
