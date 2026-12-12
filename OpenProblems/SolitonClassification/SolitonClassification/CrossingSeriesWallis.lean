import SolitonClassification.CrossingSeriesPolynomial

noncomputable section
set_option maxRecDepth 4096
open Real MeasureTheory
namespace ClosedSimilarity.CrossingSeries
open LowBending.ClosedFrenetCurve.ZeroTurnScalar

private abbrev RFn := C(ℝ,ℝ)
private def S : RFn := ⟨sin,continuous_sin⟩

private def integrate : RFn →ₗ[ℝ] ℝ where
  toFun f := ∫x in (0:ℝ)..π/2,f x
  map_add' f g := by
    exact intervalIntegral.integral_add (f.continuous.intervalIntegrable ..) (g.continuous.intervalIntegrable ..)
  map_smul' r f := by
    change (∫x in (0:ℝ)..π/2,r*f x)=r*_
    rw [intervalIntegral.integral_const_mul]

private theorem M0 : (∫x in (0:ℝ)..π/2,sin x^0)=(1/2)*π := by
  norm_num [intervalIntegral.integral_const,smul_eq_mul];ring

private theorem M1 : (∫x in (0:ℝ)..π/2,sin x^2)=(1/4)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 0
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (1:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M0]
  ring

private theorem M2 : (∫x in (0:ℝ)..π/2,sin x^4)=(3/16)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 2
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (3:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M1]
  ring

private theorem M3 : (∫x in (0:ℝ)..π/2,sin x^6)=(5/32)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 4
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (5:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M2]
  ring

private theorem M4 : (∫x in (0:ℝ)..π/2,sin x^8)=(35/256)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 6
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (7:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M3]
  ring

private theorem M5 : (∫x in (0:ℝ)..π/2,sin x^10)=(63/512)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 8
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (9:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M4]
  ring

private theorem M6 : (∫x in (0:ℝ)..π/2,sin x^12)=(231/2048)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 10
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (11:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M5]
  ring

private theorem M7 : (∫x in (0:ℝ)..π/2,sin x^14)=(429/4096)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 12
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (13:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M6]
  ring

private theorem M8 : (∫x in (0:ℝ)..π/2,sin x^16)=(6435/65536)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 14
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (15:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M7]
  ring

private theorem M9 : (∫x in (0:ℝ)..π/2,sin x^18)=(12155/131072)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 16
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (17:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M8]
  ring

private theorem M10 : (∫x in (0:ℝ)..π/2,sin x^20)=(46189/524288)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 18
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (19:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M9]
  ring

private theorem M11 : (∫x in (0:ℝ)..π/2,sin x^22)=(88179/1048576)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 20
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (21:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M10]
  ring

private theorem M12 : (∫x in (0:ℝ)..π/2,sin x^24)=(676039/8388608)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 22
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (23:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M11]
  ring

private theorem M13 : (∫x in (0:ℝ)..π/2,sin x^26)=(1300075/16777216)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 24
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (25:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M12]
  ring

private theorem M14 : (∫x in (0:ℝ)..π/2,sin x^28)=(5014575/67108864)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 26
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (27:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M13]
  ring

private theorem M15 : (∫x in (0:ℝ)..π/2,sin x^30)=(9694845/134217728)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 28
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (29:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M14]
  ring

private theorem M16 : (∫x in (0:ℝ)..π/2,sin x^32)=(300540195/4294967296)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 30
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (31:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M15]
  ring

private theorem M17 : (∫x in (0:ℝ)..π/2,sin x^34)=(583401555/8589934592)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 32
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (33:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M16]
  ring

private theorem M18 : (∫x in (0:ℝ)..π/2,sin x^36)=(2268783825/34359738368)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 34
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (35:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M17]
  ring

private theorem M19 : (∫x in (0:ℝ)..π/2,sin x^38)=(4418157975/68719476736)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 36
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (37:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M18]
  ring

private theorem M20 : (∫x in (0:ℝ)..π/2,sin x^40)=(34461632205/549755813888)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 38
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (39:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M19]
  ring

private theorem M21 : (∫x in (0:ℝ)..π/2,sin x^42)=(67282234305/1099511627776)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 40
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (41:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M20]
  ring

private theorem M22 : (∫x in (0:ℝ)..π/2,sin x^44)=(263012370465/4398046511104)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 42
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (43:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M21]
  ring

private theorem M23 : (∫x in (0:ℝ)..π/2,sin x^46)=(514589420475/8796093022208)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 44
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (45:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M22]
  ring

private theorem M24 : (∫x in (0:ℝ)..π/2,sin x^48)=(8061900920775/140737488355328)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 46
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (47:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M23]
  ring

private theorem M25 : (∫x in (0:ℝ)..π/2,sin x^50)=(15801325804719/281474976710656)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 48
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (49:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M24]
  ring

private theorem M26 : (∫x in (0:ℝ)..π/2,sin x^52)=(61989816618513/1125899906842624)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 50
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (51:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M25]
  ring

private theorem M27 : (∫x in (0:ℝ)..π/2,sin x^54)=(121683714103007/2251799813685248)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 52
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (53:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M26]
  ring

private theorem M28 : (∫x in (0:ℝ)..π/2,sin x^56)=(956086325095055/18014398509481984)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 54
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (55:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M27]
  ring

private theorem M29 : (∫x in (0:ℝ)..π/2,sin x^58)=(1879204156221315/36028797018963968)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 56
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (57:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M28]
  ring

private theorem M30 : (∫x in (0:ℝ)..π/2,sin x^60)=(7391536347803839/144115188075855872)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 58
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (59:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M29]
  ring

private theorem M31 : (∫x in (0:ℝ)..π/2,sin x^62)=(14544636039226909/288230376151711744)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 60
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (61:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M30]
  ring

private theorem M32 : (∫x in (0:ℝ)..π/2,sin x^64)=(916312070471295267/18446744073709551616)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 62
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (63:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M31]
  ring

private theorem M33 : (∫x in (0:ℝ)..π/2,sin x^66)=(1804857108504066435/36893488147419103232)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 64
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (65:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M32]
  ring

private def P (m : ℝ) : RFn :=
    (1:ℝ) • (S^0)+
    ((1/2)*m^1-1*m^0) • (S^2)+
    ((3/8)*m^2-(1/2)*m^1) • (S^4)+
    ((5/16)*m^3-(3/8)*m^2) • (S^6)+
    ((35/128)*m^4-(5/16)*m^3) • (S^8)+
    ((63/256)*m^5-(35/128)*m^4) • (S^10)+
    ((231/1024)*m^6-(63/256)*m^5) • (S^12)+
    ((429/2048)*m^7-(231/1024)*m^6) • (S^14)+
    ((6435/32768)*m^8-(429/2048)*m^7) • (S^16)+
    ((12155/65536)*m^9-(6435/32768)*m^8) • (S^18)+
    ((46189/262144)*m^10-(12155/65536)*m^9) • (S^20)+
    ((88179/524288)*m^11-(46189/262144)*m^10) • (S^22)+
    ((676039/4194304)*m^12-(88179/524288)*m^11) • (S^24)+
    ((1300075/8388608)*m^13-(676039/4194304)*m^12) • (S^26)+
    ((5014575/33554432)*m^14-(1300075/8388608)*m^13) • (S^28)+
    ((9694845/67108864)*m^15-(5014575/33554432)*m^14) • (S^30)+
    ((300540195/2147483648)*m^16-(9694845/67108864)*m^15) • (S^32)+
    ((583401555/4294967296)*m^17-(300540195/2147483648)*m^16) • (S^34)+
    ((2268783825/17179869184)*m^18-(583401555/4294967296)*m^17) • (S^36)+
    ((4418157975/34359738368)*m^19-(2268783825/17179869184)*m^18) • (S^38)+
    ((34461632205/274877906944)*m^20-(4418157975/34359738368)*m^19) • (S^40)+
    ((67282234305/549755813888)*m^21-(34461632205/274877906944)*m^20) • (S^42)+
    ((263012370465/2199023255552)*m^22-(67282234305/549755813888)*m^21) • (S^44)+
    ((514589420475/4398046511104)*m^23-(263012370465/2199023255552)*m^22) • (S^46)+
    ((8061900920775/70368744177664)*m^24-(514589420475/4398046511104)*m^23) • (S^48)+
    ((15801325804719/140737488355328)*m^25-(8061900920775/70368744177664)*m^24) • (S^50)+
    ((61989816618513/562949953421312)*m^26-(15801325804719/140737488355328)*m^25) • (S^52)+
    ((121683714103007/1125899906842624)*m^27-(61989816618513/562949953421312)*m^26) • (S^54)+
    ((956086325095055/9007199254740992)*m^28-(121683714103007/1125899906842624)*m^27) • (S^56)+
    ((1879204156221315/18014398509481984)*m^29-(956086325095055/9007199254740992)*m^28) • (S^58)+
    ((7391536347803839/72057594037927936)*m^30-(1879204156221315/18014398509481984)*m^29) • (S^60)+
    ((14544636039226909/144115188075855872)*m^31-(7391536347803839/72057594037927936)*m^30) • (S^62)+
    ((916312070471295267/9223372036854775808)*m^32-(14544636039226909/144115188075855872)*m^31) • (S^64)+
    (0-(916312070471295267/9223372036854775808)*m^32) • (S^66)

private theorem evaluate (m x : ℝ) : P m x=cos x^2*Q32 (m*sin x^2) := by
  simp only [P,S,Q32,ContinuousMap.coe_add,ContinuousMap.coe_pow,ContinuousMap.coe_smul,
    Pi.add_apply,Pi.pow_apply,Pi.smul_apply,ContinuousMap.coe_mk,smul_eq_mul]
  rw [Real.cos_sq']
  ring

set_option maxHeartbeats 3000000 in
private theorem polynomial_integral (m : ℝ) : integrate (P m)=π/4*R32 m := by
  simp only [P,map_add,map_smul,smul_eq_mul]
  have val (k : ℕ) : integrate (S^k)=(∫x in (0:ℝ)..π/2,sin x^k) := rfl
  simp only [val,M0,M1,M2,M3,M4,M5,M6,M7,M8,M9,M10,M11,M12,M13,M14,M15,M16,M17,M18,M19,M20,M21,M22,M23,M24,M25,M26,M27,M28,M29,M30,M31,M32,M33,R32]
  ring

theorem elliptic_band_lower {m : ℝ} (hm : 0≤m) (h1 : m<1) : π/4*R32 m≤ellipticIntegral m := by
  have pos (x : ℝ) : 0<1-m*sin x^2 := by
    have le : sin x^2≤1 := by nlinarith only [Real.sin_sq_add_cos_sq x,sq_nonneg (cos x)]
    linarith only [mul_le_mul_of_nonneg_left le hm,h1]
  have cont : Continuous (fun x:ℝ=>cos x^2/√(1-m*sin x^2)) := by
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro x
    exact (Real.sqrt_pos.2 (pos x)).ne'
  rw [←polynomial_integral]
  apply intervalIntegral.integral_mono_on (by positivity) ((P m).continuous.intervalIntegrable ..)
    (cont.intervalIntegrable ..)
  intro x _
  rw [evaluate]
  simpa only [div_eq_mul_inv,one_mul] using
    mul_le_mul_of_nonneg_left (series_lower (mul_nonneg hm (sq_nonneg (sin x))) (by linarith only [pos x])) (sq_nonneg (cos x))

end ClosedSimilarity.CrossingSeries
#print axioms ClosedSimilarity.CrossingSeries.elliptic_band_lower
