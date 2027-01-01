theory Four_Planes
  imports Meeting_Classes Far_Plane_Numbers
begin

subsection \<open>Step 4: four planes through one vector\<close>

definition four_planes :: "('k \<Rightarrow> complex ^ 2 ^ 'd::finite) \<Rightarrow> complex ^ 'd \<Rightarrow> (4 \<Rightarrow> complex ^ 'd) \<Rightarrow> (4 \<Rightarrow> 'k) \<Rightarrow> (4 \<Rightarrow> real) \<Rightarrow> bool" where
  "four_planes V v u pl \<sigma> \<longleftrightarrow> inj pl \<and> cinner v v = 1 \<and> (\<forall>a. \<sigma> a * \<sigma> a = 1) \<and> (\<forall>a. cinner v (u a) = 0) \<and>
     (\<forall>a. col (V (pl a)) 1 = of_real (\<sigma> a) *s v) \<and> (\<forall>a. col (V (pl a)) 2 = of_real (\<sigma> a) *s u a) \<and>
     (\<forall>a b. cinner (u a) (u b) = (if a = b then 1 else - 1 / 3)) \<and>
     (\<forall>k. k \<notin> range pl \<longrightarrow> cinner v (col (V k) 1) = 0)"

theorem four_planes_exist:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes M: "meeting_planes V e s n i j" and T: "vector_condition \<tau> \<xi> \<eta> s n" and t0: "\<tau> \<noteq> 0"
  shows "\<exists>v u pl \<sigma>. four_planes V v u pl \<sigma> \<and> pl 1 = i \<and> pl 2 = j"
proof -
  note M' = meeting_planesD[OF M] and P = meeting_products[OF M]
  let ?A = "{l. l \<noteq> i \<and> l \<noteq> j \<and> (adj (V i) ** V l) $ 1 $ 1 \<noteq> 0}"
  obtain l m where lm: "l \<noteq> m" and A: "?A = {l, m}" and sl: "(s l i)\<^sup>2 = 1" and sm: "(s m i)\<^sup>2 = 1"
    using type_A_one_class[OF M T t0] by blast
  have l: "l \<noteq> i" "l \<noteq> j" "(adj (V i) ** V l) $ 1 $ 1 \<noteq> 0" and m: "m \<noteq> i" "m \<noteq> j" "(adj (V i) ** V m) $ 1 $ 1 \<noteq> 0"
    using A by blast+
  define pl :: "4 \<Rightarrow> 'k" where "pl a = (if a = 1 then i else if a = 2 then j else if a = 3 then l else m)" for a
  define \<sigma> :: "4 \<Rightarrow> real" where "\<sigma> a = (if a = 1 \<or> a = 2 then 1 else if a = 3 then s l i else s m i)" for a
  define v where "v = col (V i) 1"
  define u where "u a = of_real (\<sigma> a) *s col (V (pl a)) 2" for a
  have pe: "pl 1 = i" "pl 2 = j" "pl 3 = l" "pl 4 = m" and se: "\<sigma> 1 = 1" "\<sigma> 2 = 1" "\<sigma> 3 = s l i" "\<sigma> 4 = s m i"
    by (simp_all add: pl_def \<sigma>_def)
  have inj: "pl a \<noteq> pl b" if "a \<noteq> b" for a b
    using that exhaust_4[of a] exhaust_4[of b] M'(5) l m lm by (elim disjE) (simp_all add: pe)
  have ss: "\<sigma> a * \<sigma> a = 1" for a
    using exhaust_4[of a] sl sm by (elim disjE) (simp_all add: se power2_eq_square)
  hence ssc: "complex_of_real (\<sigma> a) * of_real (\<sigma> a) = 1" for a by (metis of_real_1 of_real_mult)
  have vv: "cinner v v = 1" unfolding v_def P(1) by simp
  note Cs = cinner_diff_left cinner_diff_right cinner_scale_left cinner_scale_right
  have B: "col (V k) 1 = of_real (s k i) *s v \<and> cinner v (col (V k) 2) = 0"
    if k: "k \<noteq> i" "k \<noteq> j" "(adj (V i) ** V k) $ 1 $ 1 \<noteq> 0" and s1: "(s k i)\<^sup>2 = 1" for k
  proof -
    note TA = type_A_products[OF M k]
    have "plane_beta n i k = 0" using TA(2) s1 by simp
    hence z: "cinner v (col (V k) 2) = 0" using TA(4)[of i] unfolding v_def by simp
    have a: "cinner v (col (V k) 1) = of_real (s k i)" using TA(3)[of i] unfolding v_def by simp
    have a': "cinner (col (V k) 1) v = of_real (s k i)" unfolding cinner_commute[of _ v] cinner_commute[of "col (V k) 1"] a by simp
    have sc: "complex_of_real (s k i) * of_real (s k i) = 1" using s1 by (metis of_real_1 of_real_mult power2_eq_square)
    have "cinner (col (V k) 1 - of_real (s k i) *s v) (col (V k) 1 - of_real (s k i) *s v) = 0"
      unfolding Cs a a' vv P(1) using sc by simp
    hence "col (V k) 1 = of_real (s k i) *s v" unfolding cinner_self_zero by simp
    thus ?thesis using z by blast
  qed
  have c1: "col (V (pl a)) 1 = of_real (\<sigma> a) *s v" for a
    using exhaust_4[of a] B[OF l sl] B[OF m sm] P(2) by (elim disjE) (simp_all add: pe se v_def)
  have v2: "cinner v (col (V (pl a)) 2) = 0" for a
    using exhaust_4[of a] B[OF l sl] B[OF m sm] P(1)[of i 1 2] P(1)[of j 1 2] P(2) by (elim disjE) (simp_all add: pe v_def)
  have c2: "col (V (pl a)) 2 = of_real (\<sigma> a) *s u a" for a
    unfolding u_def vector_smult_assoc ssc by simp
  have uu: "cinner (u a) (u b) = (if a = b then 1 else - 1 / 3)" for a b
  proof (cases "a = b")
    case True
    show ?thesis unfolding True u_def Cs P(1) using ssc[of b] by simp
  next
    case False
    note jk = inj[OF False]
    note G = plane_dataD(6)[OF M'(2) jk, folded cinner_col]
    have 1: "cinner (col (V (pl a)) 1) (col (V (pl b)) 2) = 0" unfolding c1 Cs v2 by simp
    have 2: "cinner (col (V (pl a)) 1) (col (V (pl b)) 1) = of_real (\<sigma> a * \<sigma> b)" unfolding c1 Cs vv by simp
    have 3: "\<sigma> a * \<sigma> b * (\<sigma> a * \<sigma> b) = 1" using ss[of a] ss[of b] by (metis mult.assoc mult.commute mult_1_right)
    have "cinner (col (V (pl a)) 2) (col (V (pl b)) 2) = - of_real (\<sigma> a * \<sigma> b) / 3"
      by (rule pair_cases(2)[OF plane_dataD(1)[OF M'(2) jk] plane_dataD(5)[OF M'(2) jk] G[of 1 1] G[of 1 2] G[of 2 1] G[of 2 2] 1 2 3])
    hence "cinner (u a) (u b) = - of_real ((\<sigma> a * \<sigma> b) * (\<sigma> a * \<sigma> b)) / 3" unfolding u_def Cs by simp
    thus ?thesis unfolding 3 using False by simp
  qed
  have far: "cinner v (col (V k) 1) = 0" if "k \<notin> range pl" for k
  proof -
    have "k \<noteq> i" "k \<noteq> j" "k \<noteq> l" "k \<noteq> m" using that pe by (metis rangeI)+
    hence "k \<notin> ?A" unfolding A by simp
    thus ?thesis using \<open>k \<noteq> i\<close> \<open>k \<noteq> j\<close> unfolding v_def cinner_col by simp
  qed
  have "cinner v (u a) = 0" for a unfolding u_def Cs v2 by simp
  hence "four_planes V v u pl \<sigma>"
    unfolding four_planes_def using inj vv ss c1 c2 uu far by (auto simp: inj_on_def)
  thus ?thesis using pe by blast
qed

subsection \<open>A plane that is orthogonal to the common vector\<close>

definition q3 :: complex where "q3 = of_real (1 / sqrt 3)"

lemma q3: "q3 * q3 = 1 / 3" "cnj q3 = q3" "q3 \<noteq> 0"
  by (simp_all add: q3_def of_real_mult[symmetric] del: of_real_mult)

definition offdiag :: "complex ^ 2 \<Rightarrow> complex" where "offdiag \<xi> = 2 * q3 * cnj (\<xi> $ 1) * \<xi> $ 2"
definition second_weight :: "complex ^ 2 \<Rightarrow> real" where "second_weight \<xi> = 2 / 3 * (cmod (\<xi> $ 2))\<^sup>2"

lemma far_plane_data:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes F: "four_planes V v u pl \<sigma>" and D: "plane_data V e s n" and T: "vector_condition \<tau> \<xi> \<eta> s n" and k: "k \<notin> range pl"
  shows "\<exists>\<zeta> \<epsilon> r. cmod \<zeta> = 1 \<and> cinner v (\<zeta> *s col (V k) 1) = 0 \<and> cinner v (\<zeta> *s col (V k) 2) = q3 \<and>
     (\<forall>a. cmod (\<epsilon> a) = 1 \<and> cinner (u a) (\<zeta> *s col (V k) 1) = q3 * (\<epsilon> a)\<^sup>2 \<and>
          cinner (u a) (\<zeta> *s col (V k) 2) = 2 / 3 * (of_real (r a) * \<epsilon> a) \<and>
          (dot (\<epsilon> a) (offdiag \<xi>) + r a * second_weight \<xi>) * (dot (\<epsilon> a) (offdiag \<eta>) + r a * second_weight \<eta>) = \<tau>)"
proof -
  have ss: "complex_of_real (\<sigma> a) * of_real (\<sigma> a) = 1" for a
    using F unfolding four_planes_def by (metis of_real_1 of_real_mult)
  have c1: "col (V (pl a)) 1 = of_real (\<sigma> a) *s v" and c2: "col (V (pl a)) 2 = of_real (\<sigma> a) *s u a" for a
    using F unfolding four_planes_def by blast+
  have far: "cinner v (col (V k) 1) = 0" using F k unfolding four_planes_def by blast
  define g where "g = cinner v (col (V k) 2)"
  define z where "z a = Complex (n (pl a) k $ 1) (n (pl a) k $ 2)" for a
  define r where "r a = s (pl a) k" for a
  define E where "E a = e (pl a) k" for a
  have R: "(z a * cnj (z a) = 1 / 3) \<and> of_real (\<sigma> a) * g = E a * cnj (z a) \<and> of_real (\<sigma> a) * cinner (u a) (col (V k) 1) = E a * z a \<and>
      of_real (\<sigma> a) * cinner (u a) (col (V k) 2) = E a * of_real (2 / 3 * r a) \<and> n (pl a) k $ 3 = - (r a / 3) \<and> E a * cnj (E a) = 1" for a
  proof -
    have jk: "pl a \<noteq> k" using k by blast
    note G = plane_dataD(6)[OF D jk, folded cinner_col, unfolded c1 c2 cinner_scale_left complex_cnj_complex_of_real pauli_mat_entries, folded E_def r_def]
    have "E a * cnj (E a) = 1" unfolding E_def by (rule phase_square[OF D jk])
    moreover have n3: "n (pl a) k $ 3 = - (r a / 3)"
    proof -
      have "E a * Complex (r a / 3 + n (pl a) k $ 3) 0 = 0" using G[of 1 1] unfolding c1 c2 cinner_scale_left far pauli_mat_entries by simp
      moreover have "E a \<noteq> 0" using \<open>E a * cnj (E a) = 1\<close> by auto
      ultimately have "Complex (r a / 3 + n (pl a) k $ 3) 0 = 0" by simp
      hence "r a / 3 + n (pl a) k $ 3 = 0" by (simp add: complex_eq_iff)
      thus ?thesis by linarith
    qed
    moreover have "z a * cnj (z a) = 1 / 3"
    proof -
      have "(n (pl a) k $ 1)\<^sup>2 + (n (pl a) k $ 2)\<^sup>2 = 1 / 3"
        using plane_dataD(5)[OF D jk] n3 by (simp add: inner_vec_def sum_3 power2_eq_square r_def)
      hence "(cmod (z a))\<^sup>2 = 1 / 3" unfolding z_def cmod_power2 by simp
      hence "z a * cnj (z a) = of_real (1 / 3)" unfolding complex_norm_square[symmetric] by (rule arg_cong)
      thus ?thesis by simp
    qed
    moreover have "of_real (\<sigma> a) * g = E a * cnj (z a)" "of_real (\<sigma> a) * cinner (u a) (col (V k) 1) = E a * z a"
      "of_real (\<sigma> a) * cinner (u a) (col (V k) 2) = E a * of_real (2 / 3 * r a)"
      using G[of 1 2] G[of 2 1] G[of 2 2] n3
      unfolding c1 c2 cinner_scale_left pauli_mat_entries g_def z_def r_def by (simp_all add: complex_eq_iff)
    ultimately show ?thesis by blast
  qed
  have gg: "g * cnj g = 1 / 3"
  proof -
    have "g * cnj g = (of_real (\<sigma> 1) * of_real (\<sigma> 1)) * (g * cnj g)" unfolding ss by simp
    also have "\<dots> = (of_real (\<sigma> 1) * g) * cnj (of_real (\<sigma> 1) * g)" by (simp add: mult_ac)
    also have "\<dots> = (E 1 * cnj (E 1)) * (z 1 * cnj (z 1))" using R[of 1] by (simp add: mult_ac)
    also have "\<dots> = 1 / 3" using R[of 1] by simp
    finally show ?thesis .
  qed
  hence g0: "g \<noteq> 0" by auto
  define \<zeta> where "\<zeta> = q3 / g"
  define \<epsilon> where "\<epsilon> a = 3 * q3 * z a" for a
  have zg: "\<zeta> * g = q3" using g0 by (simp add: \<zeta>_def)
  have key: "\<zeta> * of_real (\<sigma> a) * E a = \<epsilon> a" for a
  proof -
    have "E a \<noteq> 0" "z a \<noteq> 0" using R[of a] by auto
    have "(\<zeta> * of_real (\<sigma> a) * E a) * cnj (z a) = \<zeta> * of_real (\<sigma> a) * (of_real (\<sigma> a) * g)" using R[of a] by (simp add: mult_ac)
    also have "\<dots> = (of_real (\<sigma> a) * of_real (\<sigma> a)) * (\<zeta> * g)" by (simp only: mult_ac)
    also have "\<dots> = q3" unfolding ss zg by simp
    also have "\<dots> = \<epsilon> a * cnj (z a)"
    proof -
      have "\<epsilon> a * cnj (z a) = 3 * q3 * (z a * cnj (z a))" unfolding \<epsilon>_def by (simp only: mult_ac)
      thus ?thesis using R[of a] by simp
    qed
    finally show ?thesis using \<open>z a \<noteq> 0\<close> by simp
  qed
  have un: "cmod w = 1" if "w * cnj w = 1" for w
  proof -
    have "complex_of_real ((cmod w)\<^sup>2) = 1" using that unfolding complex_norm_square .
    hence "(cmod w)\<^sup>2 = 1" by (metis of_real_eq_1_iff)
    thus ?thesis by (simp add: power2_eq_1_iff) (metis abs_norm_cancel abs_1 abs_minus_cancel)
  qed
  have e1: "cmod (\<epsilon> a) = 1" for a
  proof (rule un)
    have "\<epsilon> a * cnj (\<epsilon> a) = 9 * (q3 * q3) * (z a * cnj (z a))" unfolding \<epsilon>_def complex_cnj_mult q3(2) by simp
    thus "\<epsilon> a * cnj (\<epsilon> a) = 1" using R[of a] by (simp add: q3(1))
  qed
  have z1: "cmod \<zeta> = 1"
  proof (rule un)
    have "\<zeta> * cnj \<zeta> = (q3 * q3) / (g * cnj g)" unfolding \<zeta>_def by (simp add: q3(2))
    thus "\<zeta> * cnj \<zeta> = 1" unfolding gg q3(1) by simp
  qed
  have ez: "\<epsilon> a * z a = q3 * (\<epsilon> a)\<^sup>2" for a
  proof -
    have "q3 * (\<epsilon> a)\<^sup>2 = 3 * (q3 * q3) * (\<epsilon> a * z a)" unfolding \<epsilon>_def by algebra
    thus ?thesis unfolding q3(1) by simp
  qed
  have rest: "cinner (u a) (\<zeta> *s col (V k) 1) = q3 * (\<epsilon> a)\<^sup>2 \<and> cinner (u a) (\<zeta> *s col (V k) 2) = 2 / 3 * (of_real (r a) * \<epsilon> a) \<and>
      (dot (\<epsilon> a) (offdiag \<xi>) + r a * second_weight \<xi>) * (dot (\<epsilon> a) (offdiag \<eta>) + r a * second_weight \<eta>) = \<tau>" for a
  proof -
    have I: "cinner (u a) x = of_real (\<sigma> a) * (of_real (\<sigma> a) * cinner (u a) x)" for x
      unfolding mult.assoc[symmetric] ss by simp
    have "cinner (u a) (\<zeta> *s col (V k) 1) = (\<zeta> * of_real (\<sigma> a) * E a) * z a"
      unfolding cinner_scale_right by (subst I) (use R[of a] in \<open>simp add: mult_ac\<close>)
    hence 1: "cinner (u a) (\<zeta> *s col (V k) 1) = q3 * (\<epsilon> a)\<^sup>2" unfolding key ez .
    have "cinner (u a) (\<zeta> *s col (V k) 2) = (\<zeta> * of_real (\<sigma> a) * E a) * of_real (2 / 3 * r a)"
      unfolding cinner_scale_right by (subst I) (use R[of a] in \<open>simp add: mult_ac\<close>)
    hence 2: "cinner (u a) (\<zeta> *s col (V k) 2) = 2 / 3 * (of_real (r a) * \<epsilon> a)" unfolding key by simp
    have Q: "quad_form (pauli_mat (s (pl a) k) (n (pl a) k)) x = of_real (dot (\<epsilon> a) (offdiag x) + r a * second_weight x)" for x
    proof -
      have "cnj (\<epsilon> a) * offdiag x = 6 * (q3 * q3) * (cnj (z a) * cnj (x $ 1) * x $ 2)"
        unfolding \<epsilon>_def offdiag_def complex_cnj_mult q3(2) by simp
      also have "\<dots> = 2 * cnj (z a * x $ 1 * cnj (x $ 2))" unfolding q3(1) by simp
      finally have d: "dot (\<epsilon> a) (offdiag x) = 2 * Re (z a * x $ 1 * cnj (x $ 2))" unfolding dot_Re by (simp add: algebra_simps)
      show ?thesis
        by (subst quad_form_entries[of _ 0 "z a" "2 / 3 * r a"])
           (use R[of a] in \<open>simp_all add: pauli_mat_entries z_def[symmetric] r_def[symmetric] complex_eq_iff d second_weight_def, simp_all add: z_def\<close>)
    qed
    have jk: "pl a \<noteq> k" using k by blast
    have 3: "(dot (\<epsilon> a) (offdiag \<xi>) + r a * second_weight \<xi>) * (dot (\<epsilon> a) (offdiag \<eta>) + r a * second_weight \<eta>) = \<tau>"
      using T[unfolded vector_condition_def, rule_format, OF jk] unfolding Q of_real_mult[symmetric] of_real_eq_iff .
    show ?thesis using 1 2 3 by blast
  qed
  show ?thesis
    using z1 e1 rest far zg unfolding cinner_scale_right g_def[symmetric]
    by (intro exI[of _ \<zeta>] exI[of _ \<epsilon>] exI[of _ r]) auto
qed

lemma four_planes_expansion:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes F: "four_planes V v u pl \<sigma>" and d: "CARD('d) = 4"
  shows "cinner x y = 3 / 4 * (\<Sum>a\<in>UNIV. cinner x (u a + q3 *s v) * cinner (u a + q3 *s v) y)"
proof -
  have F': "cinner v v = 1" "cinner v (u a) = 0" "cinner (u a) (u b) = (if a = b then 1 else - 1 / 3)" for a b
    using F unfolding four_planes_def by blast+
  have uv: "cinner (u a) v = 0" for a unfolding cinner_commute[of "u a" v] F'(2) by simp
  have on: "cinner (u a + q3 *s v) (u b + q3 *s v) = (if a = b then 4 / 3 else 0)" for a b
    unfolding cinner_add_left cinner_add_right cinner_scale_left cinner_scale_right F' uv q3(2) by (simp add: q3(1))
  have "cinner x y = (\<Sum>a\<in>UNIV. cinner x (u a + q3 *s v) * cinner (u a + q3 *s v) y / (4 / 3))"
    by (rule orthogonal_expansion[OF on]) (simp_all add: d)
  thus ?thesis unfolding sum_distrib_left by (simp add: mult_ac)
qed

lemma far_plane_sums:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes F: "four_planes V v u pl \<sigma>" and d: "CARD('d) = 4" and bb: "cinner b b = 1"
    and va: "cinner v a = 0" and vb: "cinner v b = q3" and ua: "\<And>c. cinner (u c) a = q3 * (\<epsilon> c)\<^sup>2" and ub: "\<And>c. cinner (u c) b = 2 / 3 * (of_real (r c) * \<epsilon> c)"
    and e1: "\<And>c. cmod (\<epsilon> c) = 1"
  shows "(\<Sum>c\<in>UNIV. (\<epsilon> c)\<^sup>2) = 0" and "(\<Sum>c\<in>UNIV. of_real (r c) * \<epsilon> c) = 0" and "(\<Sum>c\<in>UNIV. (r c)\<^sup>2) = 2"
proof -
  note X = four_planes_expansion[OF F d]
  have F': "cinner v v = 1" "cinner v (u c) = 0" for c using F unfolding four_planes_def by blast+
  have vw: "cinner v (u c + q3 *s v) = q3" for c unfolding cinner_add_right cinner_scale_right F' by simp
  have wa: "cinner (u c + q3 *s v) a = q3 * (\<epsilon> c)\<^sup>2" for c unfolding cinner_add_left cinner_scale_left ua va by simp
  have wb: "cinner (u c + q3 *s v) b = 2 / 3 * (of_real (r c) * \<epsilon> c) + 1 / 3" for c
    unfolding cinner_add_left cinner_scale_left ub vb q3(2) q3(1) ..
  have "0 = 3 / 4 * (\<Sum>c\<in>UNIV. (q3 * q3) * (\<epsilon> c)\<^sup>2)" using X[of v a] unfolding va vw wa by (simp only: mult.assoc)
  thus "(\<Sum>c\<in>UNIV. (\<epsilon> c)\<^sup>2) = 0" unfolding sum_distrib_left[symmetric] q3(1) by simp
  have "q3 = 3 / 4 * (\<Sum>c\<in>UNIV. q3 * (2 / 3 * (of_real (r c) * \<epsilon> c) + 1 / 3))" using X[of v b] unfolding vb vw wb .
  also have "\<dots> = q3 / 2 * (\<Sum>c\<in>UNIV. of_real (r c) * \<epsilon> c) + q3"
    unfolding sum_4 by (simp add: algebra_simps)
  finally show S: "(\<Sum>c\<in>UNIV. of_real (r c) * \<epsilon> c) = 0" using q3(3) by simp
  have bw: "cinner b (u c + q3 *s v) = cnj (2 / 3 * (of_real (r c) * \<epsilon> c) + 1 / 3)" for c
    unfolding cinner_commute[of b] wb ..
  have t: "cnj (2 / 3 * w + 1 / 3) * (2 / 3 * w + 1 / 3) = 4 / 9 * (w * cnj w) + 2 / 9 * w + 2 / 9 * cnj w + 1 / 9" for w
    by (simp add: algebra_simps)
  have n: "of_real (r c) * \<epsilon> c * cnj (of_real (r c) * \<epsilon> c) = of_real ((r c)\<^sup>2)" for c
    unfolding complex_norm_square[symmetric] norm_mult e1 by simp
  have "1 = 3 / 4 * (\<Sum>c\<in>UNIV. 4 / 9 * of_real ((r c)\<^sup>2) + 2 / 9 * (of_real (r c) * \<epsilon> c) + 2 / 9 * cnj (of_real (r c) * \<epsilon> c) + 1 / 9)"
    using X[of b b] unfolding bb bw wb t n .
  also have "\<dots> = 3 / 4 * (4 / 9 * (\<Sum>c\<in>UNIV. of_real ((r c)\<^sup>2)) + 2 / 9 * (\<Sum>c\<in>UNIV. of_real (r c) * \<epsilon> c) + 2 / 9 * cnj (\<Sum>c\<in>UNIV. of_real (r c) * \<epsilon> c) + 4 / 9)"
    unfolding sum_4 complex_cnj_add by algebra
  also have "\<dots> = 1 / 3 * of_real (\<Sum>c\<in>UNIV. (r c)\<^sup>2) + 1 / 3" unfolding S of_real_sum by simp
  finally have E: "1 = 1 / 3 * complex_of_real (\<Sum>c\<in>UNIV. (r c)\<^sup>2) + 1 / 3" .
  have "w = of_real 2" if "1 = 1 / 3 * w + 1 / 3" for w :: complex
  proof -
    have "w = 3 * (1 / 3 * w + 1 / 3) - 1" by (simp add: distrib_left)
    also have "\<dots> = of_real 2" unfolding that[symmetric] by simp
    finally show ?thesis .
  qed
  from this[OF E] have "complex_of_real (\<Sum>c\<in>UNIV. (r c)\<^sup>2) = of_real 2" .
  thus "(\<Sum>c\<in>UNIV. (r c)\<^sup>2) = 2" unfolding of_real_eq_iff .
qed

text \<open>The three ways to divide the four planes into two pairs, with the pair of the plane 1 first.\<close>

definition pairing :: "4 \<Rightarrow> 4 \<Rightarrow> 4 \<Rightarrow> bool" where
  "pairing b c d \<longleftrightarrow> b = 2 \<and> c = 3 \<and> d = 4 \<or> b = 3 \<and> c = 4 \<and> d = 2 \<or> b = 4 \<and> c = 2 \<and> d = 3"

lemma sum_pairing:
  fixes f :: "4 \<Rightarrow> 'a::comm_monoid_add"
  assumes "pairing b c d"
  shows "(\<Sum>a\<in>UNIV. f a) = f 1 + f b + f c + f d"
  using assms unfolding pairing_def sum_4 by (elim disjE) (simp_all add: ac_simps)

lemma far_plane_pairing:
  fixes \<epsilon> :: "4 \<Rightarrow> complex" and r :: "4 \<Rightarrow> real" and X Y :: complex and p p' \<tau> :: real
  assumes e1: "\<And>a. cmod (\<epsilon> a) = 1" and S1: "(\<Sum>a\<in>UNIV. (\<epsilon> a)\<^sup>2) = 0" and S2: "(\<Sum>a\<in>UNIV. of_real (r a) * \<epsilon> a) = 0"
    and S3: "(\<Sum>a\<in>UNIV. (r a)\<^sup>2) = 2" and T: "\<And>a. (dot (\<epsilon> a) X + r a * p) * (dot (\<epsilon> a) Y + r a * p') = \<tau>"
  shows "\<exists>h b c d. pairing b c d \<and> cmod h = 1 \<and> (\<epsilon> b)\<^sup>2 = - (\<epsilon> 1)\<^sup>2 \<and> (\<epsilon> d)\<^sup>2 = - (\<epsilon> c)\<^sup>2 \<and>
    (\<forall>a\<in>{1, b}. of_real (r a) * \<epsilon> a = (h + cnj h * (\<epsilon> a)\<^sup>2) / 2) \<and> (\<forall>a\<in>{c, d}. of_real (r a) * \<epsilon> a = - (h + cnj h * (\<epsilon> a)\<^sup>2) / 2) \<and>
    dot X Y + p * p' = 2 * \<tau> \<and> p' * dot h X + p * dot h Y = 0 \<and>
    Re (cnj ((\<epsilon> 1)\<^sup>2) * ((X + of_real p * h) * (Y + of_real p' * h))) = 0 \<and>
    Re (cnj ((\<epsilon> c)\<^sup>2) * ((X - of_real p * h) * (Y - of_real p' * h))) = 0"
proof -
  have u: "(\<epsilon> a)\<^sup>2 * cnj ((\<epsilon> a)\<^sup>2) = 1" for a
    unfolding complex_norm_square[symmetric] norm_power e1 by simp
  have S1': "(\<epsilon> 1)\<^sup>2 + (\<epsilon> 2)\<^sup>2 + (\<epsilon> 3)\<^sup>2 + (\<epsilon> 4)\<^sup>2 = 0" using S1 unfolding sum_4 .
  obtain b c d where P: "pairing b c d" and eb: "(\<epsilon> b)\<^sup>2 = - (\<epsilon> 1)\<^sup>2" and ed: "(\<epsilon> d)\<^sup>2 = - (\<epsilon> c)\<^sup>2"
    using four_units[OF u u u u S1'] unfolding pairing_def by (elim disjE conjE) (metis add.inverse_inverse)+
  have turn: "f = \<i> * e \<or> f = - \<i> * e" if "f\<^sup>2 = - e\<^sup>2" for e f :: complex
  proof -
    have "(f - \<i> * e) * (f + \<i> * e) = f\<^sup>2 + e\<^sup>2" by (simp add: algebra_simps power2_eq_square)
    hence "(f - \<i> * e) * (f + \<i> * e) = 0" unfolding that by simp
    thus ?thesis by (auto simp: eq_neg_iff_add_eq_0)
  qed
  define h where "h = of_real (r 1) * \<epsilon> 1 + of_real (r b) * \<epsilon> b"
  define h' where "h' = of_real (r c) * \<epsilon> c + of_real (r d) * \<epsilon> d"
  have hh: "h' = - h" using S2 unfolding sum_pairing[OF P] h_def h'_def by (simp add: eq_neg_iff_add_eq_0 algebra_simps)
  have t: "\<epsilon> b = \<i> * \<epsilon> 1 \<or> \<epsilon> b = - \<i> * \<epsilon> 1" "\<epsilon> 1 = \<i> * \<epsilon> b \<or> \<epsilon> 1 = - \<i> * \<epsilon> b"
    "\<epsilon> d = \<i> * \<epsilon> c \<or> \<epsilon> d = - \<i> * \<epsilon> c" "\<epsilon> c = \<i> * \<epsilon> d \<or> \<epsilon> c = - \<i> * \<epsilon> d"
    using turn eb ed by (metis add.inverse_inverse)+
  note C1 = component_formula[OF e1 t(1) h_def] and Cb = component_formula[OF e1 t(2) h_def[unfolded add.commute[of "of_real (r 1) * \<epsilon> 1"]]]
    and Cc = component_formula[OF e1 t(3) h'_def] and Cd = component_formula[OF e1 t(4) h'_def[unfolded add.commute[of "of_real (r c) * \<epsilon> c"]]]
  have "2 * (cmod h)\<^sup>2 = 2" using S3 C1(3) Cc(3) unfolding sum_pairing[OF P] hh by simp
  hence h1: "cmod h = 1" by (simp add: power2_eq_1_iff) (metis abs_norm_cancel abs_1 abs_minus_cancel)
  have L: "dot e X + r * p = dot e (X + of_real p * h)" "dot e X - r * p = dot e (X - of_real p * h)" if "r = dot h e" for e r X p
    unfolding that dot_def by (simp_all add: algebra_simps)
  have r: "r 1 = dot h (\<epsilon> 1)" "r b = dot h (\<epsilon> b)" "r c = - dot h (\<epsilon> c)" "r d = - dot h (\<epsilon> d)"
    using C1(1) Cb(1) Cc(1) Cd(1) unfolding hh by (simp_all add: dot_def)
  let ?A = "X + of_real p * h" and ?B = "Y + of_real p' * h" and ?A' = "X - of_real p * h" and ?B' = "Y - of_real p' * h"
  have T1: "dot (\<epsilon> a) ?A * dot (\<epsilon> a) ?B = \<tau>" if "a = 1 \<or> a = b" for a
    using T[of a] that r(1,2) L(1)[of "r a" "\<epsilon> a"] by auto
  have T2: "dot (\<epsilon> a) ?A' * dot (\<epsilon> a) ?B' = \<tau>" if "a = c \<or> a = d" for a
    using T[of a] that r(3,4) L(2)[of "- r a" "\<epsilon> a"] by auto
  have s: "dot ?A ?B = 2 * \<tau>" "dot ?A' ?B' = 2 * \<tau>"
    using dot_product_sum[OF e1 t(1), of ?A ?B] dot_product_sum[OF e1 t(3), of ?A' ?B'] T1[of 1] T1[of b] T2[of c] T2[of d] by simp_all
  have hsq: "(Re h)\<^sup>2 + (Im h)\<^sup>2 = 1" using h1 by (simp add: cmod_power2[symmetric])
  have x: "dot ?A ?B = dot X Y + (p' * dot h X + p * dot h Y) + p * p' * ((Re h)\<^sup>2 + (Im h)\<^sup>2)"
    "dot ?A' ?B' = dot X Y - (p' * dot h X + p * dot h Y) + p * p' * ((Re h)\<^sup>2 + (Im h)\<^sup>2)"
    unfolding dot_def by (simp_all add: algebra_simps power2_eq_square)
  have a: "dot X Y + p * p' = 2 * \<tau>" "p' * dot h X + p * dot h Y = 0" using s unfolding x hsq by simp_all
  have q: "Re (cnj ((\<epsilon> 1)\<^sup>2) * (?A * ?B)) = 0" "Re (cnj ((\<epsilon> c)\<^sup>2) * (?A' * ?B')) = 0"
    unfolding dot_product_square[OF e1] s T1[of 1, simplified] T2[of c, simplified] by simp_all
  have k: "\<forall>a\<in>{1, b}. of_real (r a) * \<epsilon> a = (h + cnj h * (\<epsilon> a)\<^sup>2) / 2" "\<forall>a\<in>{c, d}. of_real (r a) * \<epsilon> a = - (h + cnj h * (\<epsilon> a)\<^sup>2) / 2"
    using C1(2) Cb(2) Cc(2) Cd(2) unfolding hh by simp_all
  show ?thesis using P h1 eb ed k a q by blast
qed

end
