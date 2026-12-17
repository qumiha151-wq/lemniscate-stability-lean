import SolitonClassification.Contact.Rotation

/-! A geometric centre, a periodic primitive and a point with small stress. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace ClosedSimilarity.ShapeMoments.Contact
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section

variable {L : ℝ} {f g : ℝ → ℝ}

/-- The projections of two antipodal labels center every projection. -/
theorem midpoint (l : 0<L) (p : Function.Periodic f L) (d : ∀ t, HasDerivAt f (g t) t)
    (v : ∀ t, |g t|≤1) (s : ℝ) :
    |f s-(f 0+f (L/2))/2|≤L/4 := by
  obtain ⟨t,ht,e⟩ := p.exists_mem_Ico₀ l s
  rw [e]
  have k := diff_control d v (L/2) t
  rcases le_total t (L/2) with i|i
  · have j := diff_control d v 0 t
    rw [sub_zero,abs_of_nonneg ht.1,abs_le] at j
    rw [abs_of_nonpos (sub_nonpos.mpr i),abs_le] at k
    rw [abs_le]
    constructor <;> linarith only [j.1,j.2,k.1,k.2]
  · have j := diff_control d v L t
    have r : f L=f 0 := by simpa using p 0
    rw [r,abs_of_nonpos (sub_nonpos.mpr ht.2.le),abs_le] at j
    rw [abs_of_nonneg (sub_nonneg.mpr i),abs_le] at k
    rw [abs_le]
    constructor <;> linarith only [j.1,j.2,k.1,k.2]

variable (m : Marked)
def mid (f : ℝ → ℝ) := (f 0+f (m.curve.period/2))/2
def height (s : ℝ) := m.curve.ty s*(mid m m.curve.x-m.curve.x s) +
  m.curve.tx s*(m.curve.y s-mid m m.curve.y)
def foot (s : ℝ) := m.curve.tx s*(m.curve.x s-mid m m.curve.x) +
  m.curve.ty s*(m.curve.y s-mid m m.curve.y)

theorem height_cap (s : ℝ) : |height m s|≤m.curve.period/4 := by
  let f := fun t => m.curve.tx s*m.curve.y t-m.curve.ty s*m.curve.x t
  have p : Function.Periodic f m.curve.period := fun t => by
    simp only [f,m.curve.periodic_y t,m.curve.periodic_x t]
  have e : height m s=f s-(f 0+f (m.curve.period/2))/2 := by unfold f height mid;ring
  rw [e]
  apply midpoint m.curve.period_pos p
    (fun t => ((m.curve.dy t).const_mul _).sub ((m.curve.dx t).const_mul _)) _ s
  intro t
  have x := m.curve.unit s
  have y := m.curve.unit t
  rw [abs_le]
  constructor
  · linarith only [x,y,sq_nonneg (m.curve.tx s+m.curve.ty t),sq_nonneg (m.curve.ty s-m.curve.tx t)]
  · linarith only [x,y,sq_nonneg (m.curve.tx s-m.curve.ty t),sq_nonneg (m.curve.ty s+m.curve.tx t)]

theorem height_rate (s : ℝ) : HasDerivAt (height m) (-m.curve.k s*foot m s) s := by
  apply (((m.curve.dty s).mul ((m.curve.dx s).const_sub _)).add
    ((m.curve.dtx s).mul ((m.curve.dy s).sub_const _))).congr_deriv
  unfold foot
  ring

theorem foot_rate (s : ℝ) : HasDerivAt (foot m) (1+m.curve.k s*height m s) s := by
  apply (((m.curve.dtx s).mul ((m.curve.dx s).sub_const _)).add
    ((m.curve.dty s).mul ((m.curve.dy s).sub_const _))).congr_deriv
  unfold height
  linear_combination (m.curve.unit s)

end

section

variable (m : Marked)

def credit (s : ℝ) :=
  4*(m.curve.k s^2/2*foot m s + m.curve.v s*height m s)-2*m.work s
def pay (s : ℝ) := m.curve.k s^2+2*m.across s^2-4*m.across s*height m s

theorem credit_period : Function.Periodic (credit m) m.curve.period := by
  intro s
  simp only [credit,foot,height,Marked.work,m.curve.periodic_tx s,m.curve.periodic_ty s,
    m.curve.periodic_x s,m.curve.periodic_y s,m.curve.periodic_k s,m.curve.periodic_v s,
    m.along_period s,m.across_period s]

variable {m}

theorem credit_rate (h : m.Anchored) (s : ℝ) : HasDerivAt (credit m) (pay m s) s := by
  apply (((((((m.curve.dk s).pow 2).div_const 2).mul (foot_rate m s)).add
    ((m.v_rate s).mul (height_rate m s))).const_mul 4).sub
    ((Marked.work_rate h s).const_mul 2)).congr_deriv
  simp only [pay,Pi.pow_apply]
  ring

theorem lower (m : Marked) (s : ℝ) :
    m.curve.k s^2+m.across s^2≤pay m s + m.curve.period^2/4 := by
  have v := pow_le_pow_left₀ (abs_nonneg _) (height_cap m s) 2
  rw [sq_abs] at v
  unfold pay
  linarith only [v,sq_nonneg (m.across s-2*height m s)]

theorem length_sq (h : m.Anchored) : 8≤m.curve.period^2 := by
  have p : Function.Periodic (fun t => credit m t+2*m.along t) m.curve.period :=
    fun t => by simp only [credit_period m t,m.along_period t]
  obtain ⟨s,e⟩ := cycle_zero m.curve.period_pos p
    (fun t => (credit_rate h t).add ((m.along_rate t).const_mul 2))
  rw [h.scale] at e
  linarith only [e,lower m s,sq_nonneg (m.curve.k s + m.across s)]

end

section

variable (m : Marked)
def fund (a t : ℝ) := credit m t + a*m.work t
def item (a t : ℝ) := pay m t + a*(m.curve.k t^2/2-m.across t^2)

theorem fund_period (a : ℝ) : Function.Periodic (fund m a) m.curve.period := by
  intro t
  simp only [fund,credit_period m t,Marked.work,m.along_period t,m.across_period t,
    m.curve.periodic_k t,m.curve.periodic_v t]

theorem k_budget (s : ℝ) :
    m.curve.k s^2≤pay m s + m.curve.period^2/8 := by
  have v := pow_le_pow_left₀ (abs_nonneg _) (height_cap m s) 2
  rw [sq_abs] at v
  unfold pay
  linarith only [v,sq_nonneg (m.across s-height m s)]

theorem w_budget (s : ℝ) :
    2*m.across s^2≤ item m (-2) s + m.curve.period^2/8 := by
  have v := pow_le_pow_left₀ (abs_nonneg _) (height_cap m s) 2
  rw [sq_abs] at v
  unfold item pay
  linarith only [v,sq_nonneg (m.across s-height m s)]

variable {m} {D : ℝ}

theorem fund_rate (h : m.Anchored) (a s : ℝ) :
    HasDerivAt (fund m a) (item m a s) s :=
  (credit_rate h s).add ((Marked.work_rate h s).const_mul a)

theorem low_point (h : m.Anchored) (d : m.Peak D) :
    ∃ s, 1+m.loadSq s ≤ 3/16*D*m.curve.period^2 := by
  have p : Function.Periodic
      (fun t => m.curve.k t*m.curve.v t+m.along t+(3/2*D)*credit m t) m.curve.period :=
    fun t => by simp only [m.curve.periodic_k t,m.curve.periodic_v t,m.along_period t,credit_period m t]
  obtain ⟨s,e⟩ := cycle_zero m.curve.period_pos p
    (fun t => ((m.kv_rate t).add (m.along_rate t)).add ((credit_rate h t).const_mul (3/2*D)))
  rw [h.scale] at e
  refine ⟨s,?_⟩
  linarith only [e,mul_le_mul_of_nonneg_left (k_budget m s) (zero_le_one.trans d.one),
    mul_le_mul_of_nonneg_right (d.k s) (sq_nonneg (m.curve.k s))]

end

end ClosedSimilarity.ShapeMoments.Contact
