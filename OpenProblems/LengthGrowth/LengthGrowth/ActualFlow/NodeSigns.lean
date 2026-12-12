import LengthGrowth.ActualFlow.RotatingEndpoint

noncomputable section
open Set
namespace LengthGrowth.RotatingFront

/-- Node tests at the mesh points and uniform bounds on the true ODE
trajectory inside each step. -/
structure NodeSigns (a : Profile) : Prop where
  box : ∀ i : Fin 896, ∀ t ∈ Icc (0:ℝ) 1,
    |a.k ((i.val+t)/8)| ≤ 2401/1000 ∧ |a.p ((i.val+t)/8)| ≤ 3001/1000 ∧
    |a.F ((i.val+t)/8)| ≤ 2001/1000
  center : a.k 0 = 0
  away : ∀ i : Fin 896, 49/100 ≤ |a.k ((i.val:ℝ)/8)| ∨
    119/100 ≤ |a.p ((i.val:ℝ)/8)|
  sign : ∀ i : Fin 896, if i.val < 20 then a.k ((i.val+1:ℝ)/8) < 0
    else 0 < a.k ((i.val+1:ℝ)/8)
  pos : ∀ s, 112 ≤ s → 0 < a.k s

namespace NodeSigns

private def left (i : Fin 896) : ℝ := i.val/8
private def right (i : Fin 896) : ℝ := (i.val+1)/8
private def step (i : Fin 896) := Icc (left i) (right i)

private theorem ends (i : Fin 896) : left i ∈ step i ∧ right i ∈ step i := by
  have h : left i ≤ right i := by unfold left right; linarith
  exact ⟨⟨le_rfl,h⟩,⟨h,le_rfl⟩⟩

private theorem bounds {a : Profile} (h : NodeSigns a) {i : Fin 896}
    {s : ℝ} (hs : s ∈ step i) : |a.p s| ≤ 16/5 ∧ |a.F s-a.k s^3/2| ≤ 9 := by
  have h₁ := hs.1
  have h₂ := hs.2
  unfold left at h₁
  unfold right at h₂
  have he := h.box i (8*s-i.val) ⟨by linarith, by linarith⟩
  rw [show ((i.val:ℝ)+(8*s-i.val))/8 = s by ring] at he
  refine ⟨he.2.1.trans (by norm_num), (abs_sub _ _).trans ?_⟩
  rw [abs_div,abs_pow]
  have hc : |a.k s|^3 ≤ (2401/1000:ℝ)^3 := by
    exact pow_le_pow_left₀ (abs_nonneg _) he.1 _
  rw [show |(2:ℝ)| = 2 by norm_num]
  linarith only [hc, he.2.2]

private theorem increment {f g : ℝ → ℝ} (cg : Continuous g)
    (df : ∀ z, HasDerivAt f (g z) z) {i : Fin 896} {x y m M : ℝ}
    (hx : x ∈ step i) (hy : y ∈ step i) (hxy : x ≤ y)
    (hg : ∀ z ∈ step i, m ≤ g z ∧ g z ≤ M) :
    m*(y-x) ≤ f y-f x ∧ f y-f x ≤ M*(y-x) := by
  have hc := fun z (hz : z ∈ Icc x y) => hg z
    (show z ∈ step i from ⟨hx.1.trans hz.1,hz.2.trans hy.2⟩)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := f) (f' := g)
    hxy (fun z _ => (df z).continuousAt.continuousWithinAt)
    (fun z _ => df z) (cg.intervalIntegrable ..)
  have lo := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (f := fun _ => m) (g := g) hxy
    (continuous_const.intervalIntegrable ..) (cg.intervalIntegrable ..)
    (fun z hz => (hc z hz).1)
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (f := g) (g := fun _ => M) hxy
    (cg.intervalIntegrable ..) (continuous_const.intervalIntegrable ..)
    (fun z hz => (hc z hz).2)
  rw [e,intervalIntegral.integral_const,smul_eq_mul,mul_comm] at lo
  rw [e,intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hi
  exact ⟨lo,hi⟩

private theorem variation {a : Profile} (h : NodeSigns a) {i : Fin 896}
    {s : ℝ} (hs : s ∈ step i) :
    |a.k s-a.k (left i)| ≤ 2/5 ∧ |a.p s-a.p (left i)| ≤ 9/8 := by
  have ck : Continuous a.k := continuous_iff_continuousAt.mpr fun x => (a.dk x).continuousAt
  have cp : Continuous a.p := continuous_iff_continuousAt.mpr fun x => (a.dp x).continuousAt
  have cf : Continuous a.F := continuous_iff_continuousAt.mpr fun x => (a.dF x).continuousAt
  have cq : Continuous (fun x => a.F x-a.k x^3/2) := by fun_prop
  have u := increment cp a.dk (ends i).1 hs hs.1
    (fun _ hz => abs_le.mp (bounds h hz).1)
  have v := increment cq a.dp (ends i).1 hs hs.1
    (fun _ hz => abs_le.mp (bounds h hz).2)
  have hd : s-left i ≤ 1/8 := by
    have hu := hs.2
    unfold right at hu
    unfold left
    linarith
  exact ⟨abs_le.mpr ⟨by linarith only [u.1,hd],by linarith only [u.2,hd]⟩,
    abs_le.mpr ⟨by linarith only [v.1,hd],by linarith only [v.2,hd]⟩⟩

/-- A step containing a zero has a uniform derivative sign throughout. -/
private theorem crossing {a : Profile} (h : NodeSigns a) {i : Fin 896}
    {s : ℝ} (hs : s ∈ step i) (hk : a.k s = 0) :
    a.p s ≠ 0 ∧ (StrictMonoOn a.k (step i) ∨ StrictAntiOn a.k (step i)) := by
  have k := (variation h hs).1
  rw [hk,zero_sub,abs_neg] at k
  have hp : 119/100 ≤ |a.p (left i)| :=
    (h.away i).resolve_left (not_le.mpr (k.trans_lt (by norm_num)))
  have cp : Continuous a.p := continuous_iff_continuousAt.mpr fun x => (a.dp x).continuousAt
  by_cases hn : 0 ≤ a.p (left i)
  · rw [abs_of_nonneg hn] at hp
    have pos (z : ℝ) (hz : z ∈ step i) : 1/20 ≤ a.p z := by
      linarith only [hp,(abs_le.mp (variation h hz).2).1]
    refine ⟨ne_of_gt (lt_of_lt_of_le (by norm_num) (pos s hs)),Or.inl ?_⟩
    intro x hx y hy hxy
    have e := increment cp a.dk hx hy hxy.le
      (fun z hz => And.intro (pos z hz) (abs_le.mp (bounds h hz).1).2)
    linarith only [e.1,hxy]
  rw [abs_of_neg (lt_of_not_ge hn)] at hp
  have neg (z : ℝ) (hz : z ∈ step i) : a.p z ≤ -(1/20) := by
    linarith only [hp,(abs_le.mp (variation h hz).2).2]
  refine ⟨ne_of_lt (lt_of_le_of_lt (neg s hs) (by norm_num)),Or.inr ?_⟩
  intro x hx y hy hxy
  have e := increment cp a.dk hx hy hxy.le
    (fun z hz => And.intro (abs_le.mp (bounds h hz).1).1 (neg z hz))
  linarith only [e.2,hxy]

private theorem index_eq {a : Profile} (h : NodeSigns a) {i : Fin 896}
    {s : ℝ} (hs : s ∈ step i) (hs' : 0 < s) (hk : a.k s = 0) :
    i = (20 : Fin 896) := by
  have mono := (crossing h hs hk).2
  by_cases h0 : i.val = 0
  · have hl : left i = 0 := by simp [left,h0]
    have e : a.k (left i) = a.k s := by rw [hl,h.center,hk]
    have j : left i = s := mono.elim
      (fun hm => hm.injOn (ends i).1 hs e) (fun hm => hm.injOn (ends i).1 hs e)
    exact False.elim (by linarith)
  let j : Fin 896 := ⟨i.val-1,by omega⟩
  have hj : j.val+1=i.val := by dsimp [j]; omega
  have hleft : right j = left i := by unfold right left; rw [← Nat.cast_add_one,hj]
  have sl := h.sign j
  have sr := h.sign i
  change (if j.val < 20 then a.k (right j) < 0 else 0 < a.k (right j)) at sl
  change (if i.val < 20 then a.k (right i) < 0 else 0 < a.k (right i)) at sr
  rw [hleft] at sl
  rcases lt_trichotomy i.val 20 with hlt | he | hgt
  · rw [if_pos (by omega)] at sl
    rw [if_pos hlt] at sr
    rcases mono with hm|hm
    · linarith only [sr, hk, hm.monotoneOn hs (ends i).2 hs.2]
    · linarith only [sl, hk, hm.antitoneOn (ends i).1 hs hs.1]
  · exact Fin.ext he
  · rw [if_neg (by omega)] at sl
    rw [if_neg (by omega)] at sr
    rcases mono with hm|hm
    · linarith only [sl, hk, hm.monotoneOn (ends i).1 hs hs.1]
    · linarith only [sr, hk, hm.antitoneOn hs (ends i).2 hs.2]

private theorem locate {a : Profile} (h : NodeSigns a) {s : ℝ}
    (hs : 0 < s) (hk : a.k s = 0) : s ∈ step 20 := by
  have hu : s < 112 := lt_of_not_ge (fun hge => (h.pos s hge).ne' hk)
  have hl := Nat.floor_le (show 0 ≤ 8*s by positivity)
  have ht := Nat.lt_floor_add_one (8*s)
  have hn : ⌊8*s⌋₊ < 896 := by
    exact_mod_cast (show (⌊8*s⌋₊ : ℝ) < 896 by linarith)
  let i : Fin 896 := ⟨⌊8*s⌋₊,hn⟩
  have hm : s ∈ step i := by
    change (⌊8*s⌋₊ : ℝ)/8 ≤ s ∧ s ≤ ((⌊8*s⌋₊ : ℝ)+1)/8
    constructor <;> linarith
  rw [index_eq h hm hs hk] at hm
  exact hm

theorem unique {a : Profile} (h : NodeSigns a) :
    ∃ r : ℝ, 20/8 < r ∧ r < 21/8 ∧ a.p r ≠ 0 ∧
      ∀ s, 0 < s → (a.k s = 0 ↔ s = r) := by
  have hl : a.k (20/8) < 0 := by
    have e := h.sign ⟨19,by decide⟩
    norm_num at e ⊢
    exact e
  have hr : 0 < a.k (21/8) := by
    have e := h.sign ⟨20,by decide⟩
    norm_num at e ⊢
    exact e
  have ck : Continuous a.k := continuous_iff_continuousAt.mpr fun x => (a.dk x).continuousAt
  obtain ⟨r,hm,hk⟩ := intermediate_value_Icc (f := a.k)
    (by norm_num : (20:ℝ)/8 ≤ 21/8) ck.continuousOn
    (show 0 ∈ Icc (a.k (20/8)) (a.k (21/8)) from ⟨hl.le,hr.le⟩)
  have hrl : 20/8 < r := hm.1.lt_of_ne (fun e => hl.ne (e.symm ▸ hk))
  have hru : r < 21/8 := hm.2.lt_of_ne (fun e => hr.ne' (e ▸ hk))
  have hh := locate h (by linarith only [hrl]) hk
  obtain ⟨hp,mono⟩ := crossing h hh hk
  refine ⟨r,hrl,hru,hp,fun s hs => ⟨fun hz => ?_, fun e => e.symm ▸ hk⟩⟩
  have hloc := locate h hs hz
  exact mono.elim (fun hu => hu.injOn hloc hh (hz.trans hk.symm))
    (fun hu => hu.injOn hloc hh (hz.trans hk.symm))

end NodeSigns
end LengthGrowth.RotatingFront
#print axioms LengthGrowth.RotatingFront.NodeSigns.unique
