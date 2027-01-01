theory Two_Kinds_Triples
  imports Vanishing_Triple_L
begin

section \<open>Two kinds of triples\<close>

lemma kinds_product:
  fixes si sj sk mi mj mk \<kappa> \<eta> :: real
  assumes k: "\<kappa>\<^sup>2 + \<eta>\<^sup>2 = 1" and L: "triple_L \<kappa> sj sk si mj mk mi = 0"
    and E: "(si - \<kappa> * mi) * (mj + si * sk) + (mi - \<kappa> * si) * (sj + sk * mi) = 0" and s: "si \<noteq> 0"
  shows "\<eta>\<^sup>2 * (mj + si * sk) = (mi - \<kappa> * si) * (mk - \<kappa> * sk)"
proof -
  have e: "\<eta>\<^sup>2 = 1 - \<kappa>\<^sup>2" using k by simp
  have "si * (\<eta>\<^sup>2 * (mj + si * sk) - (mi - \<kappa> * si) * (mk - \<kappa> * sk))
      = ((si - \<kappa> * mi) * (mj + si * sk) + (mi - \<kappa> * si) * (sj + sk * mi)) - (mi - \<kappa> * si) * triple_L \<kappa> sj sk si mj mk mi"
    unfolding triple_L_def e by algebra
  also have "\<dots> = 0" unfolding E L by simp
  finally show ?thesis using s by simp
qed

lemma kinds_square:
  fixes si sj sk mi mj mk \<kappa> \<eta> :: real
  assumes k: "\<kappa>\<^sup>2 + \<eta>\<^sup>2 = 1" and Lj: "triple_L \<kappa> sj sk si mj mk mi = 0" and Li: "triple_L \<kappa> si sj sk mi mj mk = 0"
    and j: "\<eta>\<^sup>2 * (mj + si * sk) = (mi - \<kappa> * si) * (mk - \<kappa> * sk)" and i: "\<eta>\<^sup>2 * (mi + sj * sk) = (mj - \<kappa> * sj) * (mk - \<kappa> * sk)"
    and s: "si \<noteq> 0"
  shows "(mk - \<kappa> * sk)\<^sup>2 = \<eta>\<^sup>2 * (1 - sk\<^sup>2)"
proof -
  have e: "\<eta>\<^sup>2 = 1 - \<kappa>\<^sup>2" using k by simp
  have "si * ((mk - \<kappa> * sk)\<^sup>2 - \<eta>\<^sup>2 * (1 - sk\<^sup>2)) = (mk - \<kappa> * sk) * triple_L \<kappa> sj sk si mj mk mi
      - \<kappa> * (\<eta>\<^sup>2 * (mi + sj * sk) - (mj - \<kappa> * sj) * (mk - \<kappa> * sk)) + sk * (\<eta>\<^sup>2 * (mj + si * sk) - (mi - \<kappa> * si) * (mk - \<kappa> * sk))
      - \<eta>\<^sup>2 * triple_L \<kappa> si sj sk mi mj mk"
    unfolding triple_L_def e by algebra
  also have "\<dots> = 0" unfolding i j Li Lj by simp
  finally show ?thesis using s by simp
qed

proposition two_kinds:
  fixes s1 s2 s3 m1 m2 m3 \<kappa> \<eta> :: real
  assumes k: "\<kappa>\<^sup>2 + \<eta>\<^sup>2 = 1"
    and L1: "triple_L \<kappa> s1 s2 s3 m1 m2 m3 = 0" and L2: "triple_L \<kappa> s2 s3 s1 m2 m3 m1 = 0" and L3: "triple_L \<kappa> s3 s1 s2 m3 m1 m2 = 0"
    and E12: "(s1 - \<kappa> * m1) * (m2 + s1 * s3) + (m1 - \<kappa> * s1) * (s2 + s3 * m1) = 0"
    and E13: "(s1 - \<kappa> * m1) * (m3 + s1 * s2) + (m1 - \<kappa> * s1) * (s3 + s2 * m1) = 0"
    and E21: "(s2 - \<kappa> * m2) * (m1 + s2 * s3) + (m2 - \<kappa> * s2) * (s1 + s3 * m2) = 0"
    and E23: "(s2 - \<kappa> * m2) * (m3 + s2 * s1) + (m2 - \<kappa> * s2) * (s3 + s1 * m2) = 0"
    and E31: "(s3 - \<kappa> * m3) * (m1 + s3 * s2) + (m3 - \<kappa> * s3) * (s1 + s2 * m3) = 0"
    and E32: "(s3 - \<kappa> * m3) * (m2 + s3 * s1) + (m3 - \<kappa> * s3) * (s2 + s1 * m3) = 0"
    and two: "s1 \<noteq> 0 \<and> s2 \<noteq> 0 \<or> s2 \<noteq> 0 \<and> s3 \<noteq> 0 \<or> s3 \<noteq> 0 \<and> s1 \<noteq> 0"
  shows "\<eta> = 0 \<and> m1 = \<kappa> * s1 \<and> m2 = \<kappa> * s2 \<and> m3 = \<kappa> * s3 \<or>
    \<eta> \<noteq> 0 \<and> (\<exists>\<theta>1 \<theta>2 \<theta>3. s1 = cos \<theta>1 \<and> s2 = cos \<theta>2 \<and> s3 = cos \<theta>3 \<and>
      m1 = - cos (\<theta>2 + \<theta>3) \<and> m2 = - cos (\<theta>3 + \<theta>1) \<and> m3 = - cos (\<theta>1 + \<theta>2) \<and>
      \<kappa> = - cos (\<theta>1 + \<theta>2 + \<theta>3) \<and> \<eta> = - sin (\<theta>1 + \<theta>2 + \<theta>3))"
proof -
  have sw: "triple_L \<kappa> a b c ma mb mc = triple_L \<kappa> a c b ma mc mb" for a b c ma mb mc
    by (simp add: triple_L_def algebra_simps)
  note L1' = L1[unfolded sw[of s1 s2 s3]] and L2' = L2[unfolded sw[of s2 s3 s1]] and L3' = L3[unfolded sw[of s3 s1 s2]]
  define q1 q2 q3 where "q1 = m1 - \<kappa> * s1" and "q2 = m2 - \<kappa> * s2" and "q3 = m3 - \<kappa> * s3"
  note q = q1_def q2_def q3_def
  have p2: "\<eta>\<^sup>2 * (m2 + s1 * s3) = q1 * q3"
  proof (cases "s1 = 0")
    case False
    show ?thesis unfolding q by (rule kinds_product[OF k L2 E12 False])
  next
    case True
    hence "s3 \<noteq> 0" using two by blast
    from kinds_product[OF k L2' E32 this] show ?thesis unfolding q by (simp add: mult_ac)
  qed
  have p3: "\<eta>\<^sup>2 * (m3 + s1 * s2) = q1 * q2"
  proof (cases "s1 = 0")
    case False
    show ?thesis unfolding q by (rule kinds_product[OF k L3' E13 False])
  next
    case True
    hence "s2 \<noteq> 0" using two by blast
    from kinds_product[OF k L3 E23 this] show ?thesis unfolding q by (simp add: mult_ac)
  qed
  have p1: "\<eta>\<^sup>2 * (m1 + s2 * s3) = q2 * q3"
  proof (cases "s2 = 0")
    case False
    show ?thesis unfolding q by (rule kinds_product[OF k L1' E21 False])
  next
    case True
    hence "s3 \<noteq> 0" using two by blast
    from kinds_product[OF k L1 E31 this] show ?thesis unfolding q by (simp add: mult_ac)
  qed
  have c: "s3 * s2 = s2 * s3" "s3 * s1 = s1 * s3" "s2 * s1 = s1 * s2" "q3 * q2 = q2 * q3" "q3 * q1 = q1 * q3" "q2 * q1 = q1 * q2"
    by (rule mult.commute)+
  have z3: "q3\<^sup>2 = \<eta>\<^sup>2 * (1 - s3\<^sup>2)"
  proof (cases "s1 = 0")
    case False
    show ?thesis unfolding q3_def by (rule kinds_square[OF k L2 L1 p2[unfolded q] p1[unfolded q] False])
  next
    case True
    hence "s2 \<noteq> 0" using two by blast
    show ?thesis unfolding q3_def by (rule kinds_square[OF k L1' L2' p1[unfolded q] p2[unfolded q] \<open>s2 \<noteq> 0\<close>])
  qed
  have z2: "q2\<^sup>2 = \<eta>\<^sup>2 * (1 - s2\<^sup>2)"
  proof (cases "s1 = 0")
    case False
    show ?thesis unfolding q2_def by (rule kinds_square[OF k L3' L1' p3[unfolded q] p1[unfolded c(1)[symmetric] c(4)[symmetric], unfolded q] False])
  next
    case True
    hence "s3 \<noteq> 0" using two by blast
    show ?thesis unfolding q2_def by (rule kinds_square[OF k L1 L3 p1[unfolded c(1)[symmetric] c(4)[symmetric], unfolded q] p3[unfolded q] \<open>s3 \<noteq> 0\<close>])
  qed
  have z1: "q1\<^sup>2 = \<eta>\<^sup>2 * (1 - s1\<^sup>2)"
  proof (cases "s2 = 0")
    case False
    show ?thesis unfolding q1_def
      by (rule kinds_square[OF k L3 L2 p3[unfolded c(3)[symmetric] c(6)[symmetric], unfolded q] p2[unfolded c(2)[symmetric] c(5)[symmetric], unfolded q] False])
  next
    case True
    hence "s3 \<noteq> 0" using two by blast
    show ?thesis unfolding q1_def
      by (rule kinds_square[OF k L2' L3' p2[unfolded c(2)[symmetric] c(5)[symmetric], unfolded q] p3[unfolded c(3)[symmetric] c(6)[symmetric], unfolded q] \<open>s3 \<noteq> 0\<close>])
  qed
  show ?thesis
  proof (cases "\<eta> = 0")
    case True
    hence "q1 = 0" "q2 = 0" "q3 = 0" using z1 z2 z3 by simp_all
    thus ?thesis using True unfolding q by simp
  next
    case False
    have ang: "\<exists>\<theta>. s = cos \<theta> \<and> x = \<eta> * sin \<theta>" if "x\<^sup>2 = \<eta>\<^sup>2 * (1 - s\<^sup>2)" for s x :: real
    proof -
      have "s\<^sup>2 + (x / \<eta>)\<^sup>2 = 1" using that False by (simp add: power_divide)
      then obtain \<theta> where "s = cos \<theta>" "x / \<eta> = sin \<theta>" by (rule sincos_total_2pi) blast
      thus ?thesis using False by (intro exI[of _ \<theta>]) (simp add: field_simps)
    qed
    obtain \<theta>1 where 1: "s1 = cos \<theta>1" "q1 = \<eta> * sin \<theta>1" using ang[OF z1] by blast
    obtain \<theta>2 where 2: "s2 = cos \<theta>2" "q2 = \<eta> * sin \<theta>2" using ang[OF z2] by blast
    obtain \<theta>3 where 3: "s3 = cos \<theta>3" "q3 = \<eta> * sin \<theta>3" using ang[OF z3] by blast
    have m: "m = - cos (a + b)" if "\<eta>\<^sup>2 * (m + cos a * cos b) = (\<eta> * sin a) * (\<eta> * sin b)" for m a b
    proof -
      have "\<eta>\<^sup>2 * (m + cos a * cos b) = \<eta>\<^sup>2 * (sin a * sin b)" unfolding that by (simp add: power2_eq_square)
      hence "m + cos a * cos b = sin a * sin b" using False by simp
      thus ?thesis by (simp add: cos_add)
    qed
    have M1: "m1 = - cos (\<theta>2 + \<theta>3)" by (rule m) (use p1 1 2 3 in simp)
    have M2: "m2 = - cos (\<theta>3 + \<theta>1)" by (rule m) (use p2 1 2 3 in \<open>simp add: mult_ac\<close>)
    have M3: "m3 = - cos (\<theta>1 + \<theta>2)" by (rule m) (use p3 1 2 3 in simp)
    have A: "- cos (\<theta>1 + \<theta>2) = \<eta> * sin \<theta>3 + \<kappa> * cos \<theta>3"
      using 3 unfolding q3_def M3 by simp
    have B: "\<eta> * cos \<theta>3 - \<kappa> * sin \<theta>3 = - sin (\<theta>1 + \<theta>2)"
    proof -
      have r: "s3 - \<kappa> * m3 + s1 * q2 + s2 * q1 = 0"
        using L3 unfolding triple_L_def q by (simp add: algebra_simps)
      have "s3 - \<kappa> * m3 = \<eta>\<^sup>2 * s3 - \<kappa> * q3" unfolding q3_def using k by algebra
      hence "\<eta>\<^sup>2 * cos \<theta>3 - \<kappa> * (\<eta> * sin \<theta>3) + cos \<theta>1 * (\<eta> * sin \<theta>2) + cos \<theta>2 * (\<eta> * sin \<theta>1) = 0"
        using r 1 2 3 by simp
      hence "\<eta> * (\<eta> * cos \<theta>3 - \<kappa> * sin \<theta>3 + sin (\<theta>1 + \<theta>2)) = 0"
        by (simp add: sin_add algebra_simps power2_eq_square)
      hence "\<eta> * cos \<theta>3 - \<kappa> * sin \<theta>3 + sin (\<theta>1 + \<theta>2) = 0" using False by simp
      thus ?thesis by linarith
    qed
    have sc: "(sin \<theta>3)\<^sup>2 + (cos \<theta>3)\<^sup>2 = 1" by (rule sin_cos_squared_add)
    have "\<kappa> = - cos (\<theta>1 + \<theta>2 + \<theta>3)" unfolding cos_add[of "\<theta>1 + \<theta>2" \<theta>3] using A B sc by algebra
    moreover have "\<eta> = - sin (\<theta>1 + \<theta>2 + \<theta>3)" unfolding sin_add[of "\<theta>1 + \<theta>2" \<theta>3] using A B sc by algebra
    ultimately show ?thesis using False 1(1) 2(1) 3(1) M1 M2 M3 by blast
  qed
qed

text \<open>The same statement for three planes of a family.\<close>

theorem two_kinds_planes:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes F: "plane_frame V" and D: "plane_data V e s n" and d: "CARD('d) = 4" and k16: "CARD('k) = 16"
    and ij: "i \<noteq> j" and jk: "j \<noteq> k" and ki: "k \<noteq> i"
    and two: "s j k \<noteq> 0 \<and> s k i \<noteq> 0 \<or> s k i \<noteq> 0 \<and> s i j \<noteq> 0 \<or> s i j \<noteq> 0 \<and> s j k \<noteq> 0"
  defines "\<kappa> \<equiv> Re (tri_phase e i j k)" and "\<eta> \<equiv> Im (tri_phase e i j k)"
  shows "\<eta> = 0 \<and> tri_m s n i j k = \<kappa> * s j k \<and> tri_m s n j k i = \<kappa> * s k i \<and> tri_m s n k i j = \<kappa> * s i j \<or>
    \<eta> \<noteq> 0 \<and> (\<exists>\<theta>1 \<theta>2 \<theta>3. s j k = cos \<theta>1 \<and> s k i = cos \<theta>2 \<and> s i j = cos \<theta>3 \<and>
      tri_m s n i j k = - cos (\<theta>2 + \<theta>3) \<and> tri_m s n j k i = - cos (\<theta>3 + \<theta>1) \<and> tri_m s n k i j = - cos (\<theta>1 + \<theta>2) \<and>
      \<kappa> = - cos (\<theta>1 + \<theta>2 + \<theta>3) \<and> \<eta> = - sin (\<theta>1 + \<theta>2 + \<theta>3))"
proof -
  have k: "\<kappa>\<^sup>2 + \<eta>\<^sup>2 = 1"
    using tri_phase_norm[OF D ij jk ki] by (simp add: \<kappa>_def \<eta>_def cmod_power2[symmetric])
  have p: "tri_phase e j k i = tri_phase e i j k" "tri_phase e k i j = tri_phase e i j k" by (simp_all add: tri_phase_def mult_ac)
  note L0 = triple_L_zero[OF F D d k16]
  note L = L0[OF ij jk ki] L0[OF jk ki ij] L0[OF ki ij jk]
  note T3 = triple_lemma[OF D plane_frameD(1)[OF F] d ij jk ki, folded \<kappa>_def, unfolded L add_0_left]
    and T1 = triple_lemma[OF D plane_frameD(1)[OF F] d jk ki ij, unfolded p, folded \<kappa>_def, unfolded L add_0_left]
    and T2 = triple_lemma[OF D plane_frameD(1)[OF F] d ki ij jk, unfolded p, folded \<kappa>_def, unfolded L add_0_left]
  show ?thesis
    by (rule two_kinds[OF k L(1)[unfolded tri_L_def, folded \<kappa>_def] L(2)[unfolded tri_L_def p, folded \<kappa>_def] L(3)[unfolded tri_L_def p, folded \<kappa>_def]
        T1(5) T1(6) T2(6) T2(5) T3(5) T3(6) two])
qed

end
