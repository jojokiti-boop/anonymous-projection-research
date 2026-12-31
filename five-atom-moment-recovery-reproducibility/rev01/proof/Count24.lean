import Count24Target
open Module LinearMap F23
open scoped Classical
noncomputable section
namespace F24

section
variable {X : Type} [AddCommGroup X] [Module ℝ X]

private def wedge24 (e : X ≃ₗ[ℝ] (Fin 3 → ℝ)) (i j : Fin 3) :
    X →ₗ[ℝ] Module.Dual ℝ X :=
  let f := (LinearMap.proj i).comp e.toLinearMap
  let g := (LinearMap.proj j).comp e.toLinearMap
  f.smulRight g - g.smulRight f

-- The scalar and the three independent skew forms produce four
-- linearly independent infinitesimal changes preserving the null cone.
private theorem conformal24 [FiniteDimensional ℝ X] (dim : finrank ℝ X = 3)
    (q : X ≃ₗ[ℝ] Module.Dual ℝ X) (sym : ∀ x y, q x y = q y x) :
    ∃ g : (ℝ × ℝ × ℝ × ℝ) →ₗ[ℝ] (X →ₗ[ℝ] X),
      Function.Injective g ∧ ∀ r x, q x x = 0 → q x (g r x) = 0 := by
  let e := LinearEquiv.ofFinrankEq (R := ℝ) X (Fin 3 → ℝ) (by simp [dim])
  let f : (ℝ × ℝ × ℝ × ℝ) →ₗ[ℝ] (X →ₗ[ℝ] Module.Dual ℝ X) :=
    { toFun r := r.1 • q.toLinearMap + r.2.1 • wedge24 e 0 1 +
        r.2.2.1 • wedge24 e 0 2 + r.2.2.2 • wedge24 e 1 2
      map_add' := by intro a b; simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := by intro a b; simp [smul_add, smul_smul] }
  let g : (ℝ × ℝ × ℝ × ℝ) →ₗ[ℝ] (X →ₗ[ℝ] X) :=
    { toFun r := q.symm.toLinearMap.comp (f r)
      map_add' := by intros; rw [map_add, comp_add]
      map_smul' := by intros; rw [map_smul, comp_smul, RingHom.id_apply] }
  have ev (r : ℝ × ℝ × ℝ × ℝ) (x y : X) :
      q (g r x) y = r.1 * q x y + r.2.1 * (e x 0 * e y 1 - e x 1 * e y 0) +
        r.2.2.1 * (e x 0 * e y 2 - e x 2 * e y 0) +
        r.2.2.2 * (e x 1 * e y 2 - e x 2 * e y 1) := by
    change q (q.symm (f r x)) y = _
    rw [q.apply_symm_apply]
    rfl
  refine ⟨g, (injective_iff_map_eq_zero g).mpr ?_, ?_⟩
  · rintro ⟨a,b,c,d⟩ h
    have hv (x y : X) := ev (a,b,c,d) x y
    simp only [h, LinearMap.zero_apply, map_zero] at hv
    have hq : a = 0 := by
      by_contra na
      have hz (x : X) : q x = 0 := by
        apply LinearMap.ext
        intro y
        have z := congrArg₂ (· + ·) (hv x y) (hv y x)
        simp only [sym y x, zero_add] at z
        have zz : a * q x y + a * q x y = 0 := by
          rw [z] -- simplify the right hand side via skew cancellation
          ring
        exact (mul_eq_zero.mp (add_self_eq_zero.mp zz)).resolve_left na
      have all (z : Fin 3 → ℝ) : z = 0 := by
        have h0 := q.injective ((hz (e.symm z)).trans (map_zero _).symm)
        simpa using congrArg e h0
      exact one_ne_zero (congrFun (all 1) 0)
    let u (i : Fin 3) : X := e.symm (Pi.single i 1)
    have hb := hv (u 0) (u 1)
    have hc := hv (u 0) (u 2)
    have hd := hv (u 1) (u 2)
    simp [u, hq] at hb hc hd
    exact Prod.ext hq (Prod.ext hb.symm (Prod.ext hc.symm hd.symm))
  · intro r x h
    rw [sym, ev, h]
    ring
end

-- Coefficient variations map onto all probe variations and all normal
-- tests. The kernel contains the four changes above and one freely
-- adjustable scalar for each mark. Counting also covers zero columns.
set_option maxHeartbeats 1500000 in
theorem countClaim : CountClaim := by
  intro k X J _ _ _ _ dim q sym H P hp x t c nonzero null h motion
  let V := Fin k → ℝ
  let I := Fin (2*k)
  let L : ((V →ₗ[ℝ] X) × (J → X) × (I → ℝ)) →ₗ[ℝ] (I → X) × (J → ℝ) :=
    { toFun z := (fun i => c i • z.2.1 (t i) + z.2.2 i • x (t i) - z.1 (H i),
                   fun j => q (x j) (z.2.1 j))
      map_add' := by
        intro a b
        apply Prod.ext
        · funext i
          simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, LinearMap.add_apply, smul_add,
            add_smul]
          abel
        · funext j
          exact map_add _ _ _
      map_smul' := by
        intro r a
        apply Prod.ext
        · funext i
          simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
            LinearMap.smul_apply, RingHom.id_apply, smul_sub, smul_add, mul_smul]
          rw [smul_comm (c i)]
        · funext j
          exact map_smul _ _ _ }
  have onto : Function.Surjective L := by
    rintro ⟨w,b⟩
    have hv (j) : ∃ v, q (x j) v = b j :=
      LinearMap.surjective_iff_ne_zero.mpr
        (fun e => nonzero j (q.injective (e.trans (map_zero _).symm))) (b j)
    choose v hv using hv
    choose F hF using fun i => hp (w i - c i • v (t i))
    obtain ⟨Z,v',u,hv',hm⟩ := motion F
    refine ⟨(Z,v'+v,u), Prod.ext ?_ ?_⟩
    · funext i
      change c i • (v' (t i) + v (t i)) + u i • x (t i) - Z (H i) = w i
      rw [smul_add, add_right_comm, ← hm, hF]
      abel
    · funext j
      change q (x j) (v' j + v j) = b j
      rw [map_add, hv, hv', zero_add]
  obtain ⟨g, hg, hg0⟩ := conformal24 dim q sym
  let T : ((ℝ × ℝ × ℝ × ℝ) × (J → ℝ)) →ₗ[ℝ]
      ((V →ₗ[ℝ] X) × (J → X) × (I → ℝ)) :=
    { toFun p := ((g p.1).comp P, fun j => g p.1 (x j) + p.2 j • x j,
                   fun i => -(c i * p.2 (t i)))
      map_add' := by
        intro a b
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp only [Prod.fst_add, map_add, LinearMap.add_comp]
        · funext j
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add,
            LinearMap.add_apply, add_smul]
          abel
        · funext i
          simp only [Prod.snd_add, Pi.add_apply, mul_add, neg_add]
      map_smul' := by
        intro r a
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp only [Prod.smul_fst, map_smul, RingHom.id_apply, LinearMap.smul_comp]
        · funext j
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul,
            LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul, mul_smul, smul_add]
        · funext i
          simp only [Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
          ring }
  have inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨r,a⟩ e
    have hZ : (g r).comp P = 0 := congrArg Prod.fst e
    have h0 : g r = 0 := by
      apply LinearMap.ext
      intro y
      obtain ⟨v,rfl⟩ := hp y
      exact LinearMap.congr_fun hZ v
    refine Prod.ext (hg (h0.trans (map_zero _).symm)) ?_
    funext j
    have e' : g r (x j) + a j • x j = 0 := congrFun (congrArg (fun p => p.2.1) e) j
    rw [h0, LinearMap.zero_apply, zero_add] at e'
    exact (smul_eq_zero.mp e').resolve_right (nonzero j)
  have sub : range T ≤ ker L := by
    rintro _ ⟨⟨r,a⟩,rfl⟩
    apply mem_ker.mpr
    apply Prod.ext
    · funext i
      change c i • (g r (x (t i)) + a (t i) • x (t i)) +
        (-(c i * a (t i))) • x (t i) - g r (P (H i)) = 0
      rw [h, map_smul, neg_smul, smul_add, mul_smul]
      abel
    · funext j
      change q (x j) (g r (x j) + a j • x j) = 0
      rw [map_add, hg0 r _ (null j), map_smul, null, smul_zero, add_zero]
  have lo := Submodule.finrank_mono sub
  rw [finrank_range_of_inj inj] at lo
  have eq := L.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr onto, finrank_top, finrank_prod, finrank_prod, finrank_prod,
    Module.finrank_linearMap ℝ ℝ, Module.finrank_pi_fintype ℝ (ι := I),
    Module.finrank_pi_fintype ℝ (ι := J)] at eq
  simp [V, I, dim, Module.finrank_pi_fintype] at eq
  simp [V, I, Module.finrank_prod] at lo
  omega

theorem eightClaim : EightClaim := by
  intro k X _ _ _ hk dim q sym H P hp null motion active
  let good (s : Finset (Fin (2*k))) : Prop := (∀ i ∈ s, P (H i) ≠ 0) ∧
    ∀ i ∈ s, ∀ j ∈ s, ∀ a : ℝ, P (H i) = a • P (H j) → i = j
  let S := Finset.univ.filter good
  have ne : S.Nonempty := ⟨∅, by simp [S,good]⟩
  obtain ⟨s,hs,hmax⟩ := Finset.exists_max_image S Finset.card ne
  obtain ⟨nz, diff⟩ := (Finset.mem_filter.mp hs).2
  have cv (i) (hi : P (H i) ≠ 0) : ∃ j : ↥s, ∃ a : ℝ, P (H i) = a • P (H j) := by
    by_contra bad
    have out : i ∉ s := fun h => bad ⟨⟨i,h⟩, 1, (one_smul ..).symm⟩
    have ins : good (insert i s) := by
      constructor
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hin
        · exact hi
        · exact nz _ hin
      · intro j hj l hl a h
        rcases Finset.mem_insert.mp hj with hj|hj <;> rcases Finset.mem_insert.mp hl with hl|hl
        · exact hj.trans hl.symm
        · subst j
          exact (bad ⟨⟨l,hl⟩,a,h⟩).elim
        · subst l
          have ha : a ≠ 0 := by
            intro e
            exact nz j hj (by rw [h,e,zero_smul])
          exact (bad ⟨⟨j,hj⟩, a⁻¹, by rw [h, inv_smul_smul₀ ha]⟩).elim
        · exact diff j hj l hl a h
    have low := hmax (insert i s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ins⟩)
    rw [Finset.card_insert_of_notMem out] at low
    omega
  obtain ⟨i₀,hi₀⟩ := active
  obtain ⟨j₀,_⟩ := cv i₀ hi₀
  have cover (i) : ∃ j : ↥s, ∃ a : ℝ, P (H i) = a • P (H j) := by
    by_cases h : P (H i) = 0
    · exact ⟨j₀,0,by rw [h,zero_smul]⟩
    · exact cv i h
  choose t c hc using cover
  have cnt := countClaim dim q sym H P hp (fun j : ↥s => P (H j)) t c
    (fun j => nz j j.property) (fun j => null j) hc (by
      intro F
      obtain ⟨Z,hZ,rel⟩ := motion F
      choose u hu using fun i => rel i (t i) (nz _ (t i).property) (c i) (hc i)
      exact ⟨Z,(fun j => Z (H j)+P (F j)),u,fun j => hZ j,hu⟩)
  rw [Fintype.card_coe] at cnt
  exact ⟨s,by omega,nz,diff⟩
end F24
