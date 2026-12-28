import LengthGrowth.LongChords.ZeroCorrection

/-! # Nullity of the zero set and identification on open arcs -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace LengthGrowth.LongChords.Recovery.Material.Zero

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {ρ M₀ : ℕ → ℝ} {w : ∀ n,Axis K (ρ n) (M₀ n)}
variable {X₀ X₁ W₀ W₁ S₀ : ℕ → ℝ → ℝ} {f g l v₀ q u₁ : ℝ → ℝ}

structure Column (K D m : ℝ) (ρ M₀ : ℕ → ℝ) (X₀ W₀ S₀ : ℕ → ℝ → ℝ)
    (f g l : ℝ → ℝ) : Prop where
  small : Tendsto ρ atTop (𝓝 0)
  mass : Tendsto M₀ atTop (𝓝 m)
  frame : ∀ n,∃ w : Axis K (ρ n) (M₀ n),
    w.cost≤D ∧ X₀ n=w.X ∧ W₀ n=w.raw ∧ S₀ n=w.square
  raw : Uniform W₀ g
  sq : ∀ x,Tendsto (Function.uncurry S₀) (atTop ×ˢ 𝓝 x) (𝓝 (l x))
  pos : ∀ x,Tendsto (fun n => X₀ n x) atTop (𝓝 (f x))

theorem Uniform.joint (h : Uniform W₀ g) (x) :
    Tendsto (Function.uncurry W₀) (atTop ×ˢ 𝓝 x) (𝓝 (g x)) := by
  apply ((h.ct.tendsto x).comp tendsto_snd).congr_dist
  apply Metric.tendsto_nhds.mpr
  intro ε i
  filter_upwards [tendsto_fst.eventually (Metric.tendstoUniformly_iff.mp h.conv ε i)] with p a
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact a p.2

namespace Column
variable (v₂ : Column K D m ρ M₀ X₀ W₀ S₀ f g l)
include v₂
theorem near (i : 0<l x) (h : 0<r) :
    ∃ C≥K,∃ δ : ℝ,0<δ ∧ ∀ᶠ n in atTop,∀ y,dist y x<δ →
      0<S₀ n y ∧ 1/S₀ n y≤C ∧
      |M₀ n*(W₀ n y/S₀ n y)-m*(g x/l x)|≤r := by
  have a := v₂.sq x
  have e := (v₂.mass.comp (tendsto_fst (g:=𝓝 x))).mul ((v₂.raw.joint x).div a i.ne')
  have b := (a.eventually (lt_mem_nhds (half_lt_self i))).and
    (e.eventually (Metric.ball_mem_nhds _ h))
  obtain ⟨p,u,q,w,z⟩ := eventually_prod_iff.mp b
  obtain ⟨δ,d,t⟩ := Metric.eventually_nhds_iff.mp w
  refine ⟨max K (1/(l x/2)),le_max_left _ _,δ,d,u.mono fun n j y m₁ => ?_⟩
  obtain ⟨p₁,q₁⟩ := z j (t m₁)
  exact ⟨(half_pos i).trans p₁,(one_div_le_one_div_of_le (half_pos i) p₁.le).trans
    (le_max_right _ _),by rw [←Real.dist_eq];exact (Metric.mem_ball.mp q₁).le⟩

end Column

end

/-! ## Differentiability on the positive stress locus -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {ρ M₀ : ℕ → ℝ} {w : ∀ n,Axis K (ρ n) (M₀ n)}
variable {X₀ X₁ W₀ W₁ S₀ : ℕ → ℝ → ℝ} {f g l v₀ q u₁ : ℝ → ℝ}

namespace Column
variable (v₂ : Column K D m ρ M₀ X₀ W₀ S₀ f g l)
include v₂

theorem line (i : 0<l x) (h : 0<r) :
    ∃ C δ : ℝ,0<δ ∧ ∀ᶠ n in atTop,∀ y,dist y x<δ →
      |X₀ n y-X₀ n x-m*(g x/l x)*(y-x)|≤r*|y-x|+ρ n*incCost C D := by
  obtain ⟨C,c,δ,p,t⟩ := v₂.near i h
  refine ⟨C,min δ 1,lt_min p one_pos,?_⟩
  filter_upwards [t] with n a y j
  obtain ⟨w,d,b,u,v⟩ := v₂.frame n
  rw [b]
  have e : ∀ s∈uIcc x y,0<w.square s ∧ 1/w.square s≤C ∧
      |w.stress s-m*(g x/l x)|≤r := by
    intro s z
    have l₀ : dist s x<δ := by
      apply lt_of_le_of_lt _ ((lt_min_iff.mp j).1)
      rw [Real.dist_eq,Real.dist_eq]
      rcases le_total x y with q|q
      · rw [uIcc_of_le q] at z
        rw [abs_of_nonneg (sub_nonneg.mpr z.1),abs_of_nonneg (sub_nonneg.mpr q)]
        exact sub_le_sub z.2 le_rfl
      · rw [uIcc_of_ge q] at z
        rw [abs_of_nonpos (sub_nonpos.mpr z.2),abs_of_nonpos (sub_nonpos.mpr q)]
        exact neg_le_neg (sub_le_sub z.1 le_rfl)
    have w₀ := a s l₀
    rw [u,v] at w₀
    exact w₀
  have f₀ := (lt_min_iff.mp j).2
  rw [Real.dist_eq,abs_lt] at f₀
  rcases le_total x y with q|q
  · rw [uIcc_of_le q] at e
    rw [abs_of_nonneg (sub_nonneg.mpr q)]
    exact w.local_increment ⟨q,by linarith only [f₀]⟩ c d e
  · rw [uIcc_of_ge q] at e
    rw [abs_of_nonpos (sub_nonpos.mpr q),neg_sub,
      ←abs_neg (w.X y-w.X x-_),show -(w.X y-w.X x-m*(g x/l x)*(y-x))=
        w.X x-w.X y-m*(g x/l x)*(x-y) by ring]
    exact w.local_increment ⟨q,by linarith only [f₀]⟩ c d e

theorem derivative (i : 0<l x) : HasDerivAt f (m*(g x/l x)) x := by
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro r h
  obtain ⟨C,δ,a,u⟩ := v₂.line i h
  filter_upwards [Metric.ball_mem_nhds x a] with y j
  have e := ((v₂.pos y).sub (v₂.pos x)).sub_const (m*(g x/l x)*(y-x))
  have l₀ := (v₂.small.mul_const (incCost C D)).const_add (r*|y-x|)
  rw [zero_mul,add_zero] at l₀
  simp only [Real.norm_eq_abs,smul_eq_mul,mul_comm (y-x)]
  exact le_of_tendsto_of_tendsto e.abs l₀ (u.mono fun _ b => b _ j)

theorem moving {σ : ℕ → ℝ} (i : 0<l x) (s : Tendsto σ atTop (𝓝 x)) :
    Tendsto (fun n => X₀ n (σ n)) atTop (𝓝 (f x)) := by
  obtain ⟨C,δ,a,u⟩ := v₂.line i zero_lt_one
  have e := (s.sub_const x)
  have b := (e.abs.const_mul 1).add (v₂.small.mul_const (incCost C D))
  have r := (v₂.pos x).add (e.const_mul (m*(g x/l x)))
  rw [sub_self,abs_zero,mul_zero,zero_mul,add_zero] at b
  rw [sub_self,mul_zero,add_zero] at r
  apply r.congr_dist
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ b
  filter_upwards [u,s.eventually (Metric.ball_mem_nhds _ a)] with n h j
  rw [dist_comm,Real.dist_eq,←sub_sub]
  exact h _ j
end Column

end

/-! ## An integrable inverse and a null zero set by Fatou's lemma -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}

abbrev sliceVol := volume.restrict (Ioc (0:ℝ) 1)
variable {ρ M₀ : ℕ → ℝ} {w : ∀ n,Axis K (ρ n) (M₀ n)}
variable {X₀ X₁ W₀ W₁ S₀ : ℕ → ℝ → ℝ} {f g l v₀ q u₁ : ℝ → ℝ}

namespace Column
variable (v₂ : Column K D m ρ M₀ X₀ W₀ S₀ f g l)
include v₂

theorem inverse :
    (∫⁻ x, (ENNReal.ofReal (√(l x)))⁻¹ ∂sliceVol)≤ENNReal.ofReal (K*K) := by
  choose w d p q u using v₂.frame
  let a (n : ℕ) (x : ℝ) := √(S₀ n x)+ρ n^2
  let b (n : ℕ) (x : ℝ) := (ENNReal.ofReal (a n x))⁻¹
  have ca (n) : Continuous (a n) := by
    unfold a
    rw [u n]
    exact (w n).cs.sqrt.add continuous_const
  have cb (n) : Measurable (b n) :=
    (ENNReal.continuous_ofReal.comp (ca n)).inv.measurable
  have t (x) : Tendsto (fun n => b n x) atTop (𝓝 ((ENNReal.ofReal (√(l x)))⁻¹)) := by
    have s : Tendsto (fun n => S₀ n x) atTop (𝓝 (l x)) :=
      (v₂.sq x).comp (tendsto_id.prodMk tendsto_const_nhds)
    have z := s.sqrt.add (v₂.small.pow 2)
    rw [zero_pow (by decide : 2≠0),add_zero] at z
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp z).inv
  have r (n) : (∫⁻ x,b n x ∂sliceVol)≤ENNReal.ofReal (K*K) := by
    have p := (w n).nonneg
    let g (x) := K*(w n).g x
    have m : Integrable g sliceVol := ((w n).cg.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).const_mul _
    have r : 0≤ᵐ[sliceVol] g := Eventually.of_forall fun x =>
      mul_nonneg p ((w n).pg' x).le
    have e : (∫ x, g x ∂sliceVol)≤K*K := by
      rw [show (∫ x,g x ∂sliceVol)=total g from
        (intervalIntegral.integral_of_le zero_le_one).symm]
      unfold g
      rw [total_scale]
      exact mul_le_mul_of_nonneg_left (w n).length p
    apply le_trans _ (ENNReal.ofReal_mono e)
    rw [ofReal_integral_eq_lintegral_ofReal m r]
    apply lintegral_mono
    intro x
    have z := (w n).scale
    have l₀ : (w n).energy x≤√(S₀ n x) := by
      rw [u n]
      apply Real.le_sqrt_of_sq_le
      exact le_add_of_nonneg_right (sq_nonneg _)
    have a₀ : 0<a n x := by unfold a;positivity
    have m₀ := (w n).mass
    have g₀ := (w n).pg' x
    have v : M₀ n≤(w n).g x*a n x := by
      apply (w n).density x |>.symm.trans_le
      exact mul_le_mul_of_nonneg_left (add_le_add l₀ le_rfl) g₀.le
    change (ENNReal.ofReal (a n x))⁻¹≤_
    rw [←ENNReal.ofReal_inv_of_pos a₀]
    apply ENNReal.ofReal_mono
    rw [←one_div,div_le_iff₀ a₀]
    unfold g
    exact ((div_le_iff₀ m₀).mp (w n).lower).trans
      ((mul_le_mul_of_nonneg_left v p).trans_eq (mul_assoc _ _ _).symm)
  have z := lintegral_liminf_le (μ:=sliceVol) (u:=atTop) cb
  simp_rw [(t _).liminf_eq] at z
  exact z.trans (liminf_le_of_le (h:=fun _ i => by
    obtain ⟨n,w⟩ := i.exists
    exact w.trans (r n)))

theorem positive (h : Continuous l) : ∀ᵐ x ∂sliceVol,0<l x := by
  have i := ae_lt_top (ENNReal.continuous_ofReal.comp h.sqrt).inv.measurable
    (ne_of_lt ((v₂.inverse).trans_lt ENNReal.ofReal_lt_top))
  exact i.mono fun x r => Real.sqrt_pos.mp (ENNReal.ofReal_pos.mp (ENNReal.inv_lt_top.mp r))

end Column

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Column.near
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Uniform.joint
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Column.derivative
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Column.moving
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Column.inverse
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Column.positive
