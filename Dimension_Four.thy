theory Dimension_Four
  imports Entanglement_Breaking Plane_Rotations Two_Rotations
begin

section \<open>Dimension four\<close>

text \<open>The map $\Phi_t(X)=\mathrm{Tr}(X)I+tX$ on the $4\times4$ matrices is not a sum of
sixteen or fewer maps $X\mapsto RXR^*$ with $R$ of rank one, unless $t=0$ or $t=1$.\<close>

lemma no_plane_family_four:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 4"
  assumes F0: "plane_frame V" and D0: "plane_data V e0 s n" and T: "trace_condition t s n"
    and k16: "CARD('k) = 16" and t: "t \<noteq> 0" "t < 1" "- 1 \<le> 4 * t"
  shows False
proof -
  obtain i :: 'k where True by blast
  obtain W :: "'k \<Rightarrow> complex ^ 2 ^ 4" and e where F: "plane_frame W" and D: "plane_data W e s n" and st: "\<And>l. l \<noteq> i \<Longrightarrow> e i l = 1"
    using star_phases[OF F0 D0, of i] by blast
  have s1: "\<bar>s i k\<bar> < 1" if "k \<noteq> i" for k
    by (rule planes_do_not_meet[OF F D T _ k16 t]) (use that in simp_all)
  have nu1: "(nu 4 t)\<^sup>2 \<le> 1" using nu_bounds(3)[of 4 t] t by simp
  have nu2: "(nu 4 t)\<^sup>2 = (1 + 4 * t) / (4 + t)" unfolding nu_def using t by (simp add: mult.commute)
  obtain \<xi> \<eta> :: "complex ^ 2" where nx: "norm \<xi> = 1" and ny: "norm \<eta> = 1" and VC: "vector_condition (tau 4 t) \<xi> \<eta> s n"
    and xy: "(cmod (cinner \<xi> \<eta>))\<^sup>2 = (nu 4 t)\<^sup>2"
    using trace_condition_vectors[OF T nu1] by blast
  define \<tau> where "\<tau> = tau 4 t"
  have t0: "\<tau> \<noteq> 0" and t4: "\<tau> = t / (4 + t)" unfolding \<tau>_def tau_def using t by simp_all
  let ?w = "wedge (W i)" and ?N = "{k. k \<noteq> i \<and> s i k \<noteq> 0}"
  define g h :: "real ^ 6" where "g = (\<chi> j. sqrt 6 * Re (?w $ j))" and "h = (\<chi> j. sqrt 6 * Im (?w $ j))"
  let ?f = "val g h"
  obtain a b where A: "axis_system ?N a b g h" and ab: "\<And>k. k \<noteq> i \<and> s i k \<noteq> 0 \<Longrightarrow> (Im (?f (a k) * cnj (?f (b k))))\<^sup>2 = (s i k)\<^sup>2 \<and>
        (\<forall>j. of_real (sqrt 6) * half_sum W i k $ j = ?f (a k) * of_real (a k $ j) + ?f (b k) * of_real (b k $ j))"
    using axis_system_exists[OF F D k16 st s1] unfolding g_def[symmetric] h_def[symmetric] by blast
  obtain E :: "6 \<Rightarrow> real ^ 6" where E: "\<And>i j. E i \<bullet> E j = (if i = j then 1 else 0)" and E1: "\<And>i. cmod (?f (E i)) = 1"
    and pairs: "\<And>i j. i \<noteq> j \<Longrightarrow> Im (?f (E i) * cnj (?f (E j))) \<noteq> 0 \<Longrightarrow>
        \<exists>k c d. axes ?N a b k c d \<and> (c = E i \<or> c = - E i) \<and> (d = E j \<or> d = - E j)"
    and three: "\<And>i j l. i \<noteq> j \<Longrightarrow> i \<noteq> l \<Longrightarrow> j \<noteq> l \<Longrightarrow> Im (?f (E i) * cnj (?f (E j))) \<noteq> 0 \<or> Im (?f (E i) * cnj (?f (E l))) \<noteq> 0"
    using axis_basis[OF A] by (elim exE conjE) blast
  define x y where "x = W i *v \<xi>" and "y = W i *v \<eta>"
  have ex: "\<exists>k. i \<noteq> k"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    hence "UNIV = {i}" by auto
    hence "CARD('k) = card {i}" by (rule arg_cong)
    thus False using k16 by simp
  qed
  have xx: "cinner x x = 1" "cinner y y = 1"
  proof -
    obtain k where k: "i \<noteq> k" using ex by blast
    show "cinner x x = 1" unfolding x_def by (rule rot_form_half_sum(2)[OF F D st[OF k[symmetric]] k nx])
    show "cinner y y = 1" unfolding y_def by (rule rot_form_half_sum(2)[OF F D st[OF k[symmetric]] k ny])
  qed
  have val_eq: "of_real (s i k) * quad_form (pauli_mat (s i k) (n i k)) \<zeta> = of_real (Im (?f (a k) * cnj (?f (b k)))) * rot_val (W i *v \<zeta>) (a k) (b k)"
    if k: "k \<noteq> i \<and> s i k \<noteq> 0" and z: "norm \<zeta> = 1" for k \<zeta>
  proof -
    have ik: "i \<noteq> k" and kN: "k \<in> ?N" using k by blast+
    note R = rot_form_half_sum[OF F D st[OF ik[symmetric]] ik z]
    note B = axis_systemD(5)[OF A kN]
    have "6 * rot_form (W i *v \<zeta>) (half_sum W i k) (half_sum W i k) = 2 + 2 * of_real (Im (?f (a k) * cnj (?f (b k)))) * rot_val (W i *v \<zeta>) (a k) (b k)"
      by (rule rot_form_axes[OF _ _ _ R(2)]) (use B ab[OF k] in blast)+
    moreover have "A = M * B" if "6 * ((1 + A) / 3) = 2 + 2 * M * B" for A M B :: complex
    proof -
      have "2 * A = 6 * ((1 + A) / 3) - 2" by (simp add: field_simps)
      also have "\<dots> = 2 * (M * B)" unfolding that by simp
      finally show ?thesis by (simp only: mult_cancel_left) simp
    qed
    ultimately show ?thesis unfolding R(1) by blast
  qed
  have pair_val: "rot_val x (a k) (b k) * rot_val y (a k) (b k) = of_real \<tau>" if k: "k \<noteq> i \<and> s i k \<noteq> 0" for k
  proof -
    let ?m = "complex_of_real (Im (?f (a k) * cnj (?f (b k))))"
    have m: "?m * ?m = of_real (s i k) * of_real (s i k)" 
      unfolding of_real_mult[symmetric] using ab[OF k, THEN conjunct1, unfolded power2_eq_square] by (rule arg_cong)
    have q: "quad_form (pauli_mat (s i k) (n i k)) \<xi> * quad_form (pauli_mat (s i k) (n i k)) \<eta> = of_real \<tau>"
      unfolding \<tau>_def by (rule VC[unfolded vector_condition_def, rule_format]) (use k in blast)
    have "(of_real (s i k) * of_real (s i k)) * (rot_val x (a k) (b k) * rot_val y (a k) (b k)) = (?m * rot_val x (a k) (b k)) * (?m * rot_val y (a k) (b k))"
      unfolding m[symmetric] by (simp only: mult_ac)
    also have "\<dots> = (of_real (s i k) * of_real (s i k)) * (quad_form (pauli_mat (s i k) (n i k)) \<xi> * quad_form (pauli_mat (s i k) (n i k)) \<eta>)"
      unfolding x_def y_def val_eq[OF k nx, symmetric] val_eq[OF k ny, symmetric] by (simp only: mult_ac)
    finally show ?thesis unfolding q using k by (simp only: mult_cancel_left) simp
  qed
  define J K where "J i j = Re (rot_val x (E i) (E j))" and "K i j = Re (rot_val y (E i) (E j))" for i j
  have Jc: "rot_val x (E i) (E j) = of_real (J i j)" "rot_val y (E i) (E j) = of_real (K i j)" for i j
    unfolding J_def K_def by (rule rot_val_real)+
  have anti: "J j i = - J i j" "K j i = - K i j" for i j
    unfolding J_def K_def by (simp_all add: rot_val_antisymmetric[of _ "E j" "E i"])
  have K0: "J i i = 0" "K i i = 0" for i using anti[of i i] by simp_all
  have good: "J u v * K u v = \<tau>" if uv: "u \<noteq> v" and nz: "Im (?f (E u) * cnj (?f (E v))) \<noteq> 0" for u v
  proof -
    obtain k c d where k: "axes ?N a b k c d" and c: "c = E u \<or> c = - E u" and d: "d = E v \<or> d = - E v" using pairs[OF uv nz] by blast
    have k': "k \<noteq> i \<and> s i k \<noteq> 0" and cd: "c = a k \<and> d = b k \<or> c = b k \<and> d = a k" using k unfolding axes_def by blast+
    have "rot_val x c d * rot_val y c d = rot_val x (a k) (b k) * rot_val y (a k) (b k)"
      using cd by (elim conjE disjE) (simp_all add: rot_val_antisymmetric[of _ "b k" "a k"])
    also have "\<dots> = of_real \<tau>" by (rule pair_val[OF k'])
    finally have e: "rot_val x c d * rot_val y c d = of_real \<tau>" .
    have "rot_val x (E u) (E v) * rot_val y (E u) (E v) = rot_val x c d * rot_val y c d"
      using c d by (elim disjE) (simp_all add: rot_val_uminus)
    hence "complex_of_real (J u v * K u v) = of_real \<tau>" unfolding e Jc by simp
    thus ?thesis unfolding of_real_eq_iff .
  qed
  have tc: "(cmod (cinner \<xi> \<eta>))\<^sup>2 = (1 + 4 * t) / (4 + t)" unfolding xy nu2 ..
  define \<delta> where "\<delta> = \<xi> $ 1 * \<eta> $ 2 - \<xi> $ 2 * \<eta> $ 1"
  have I: "(adj (W i) ** W i) $ p $ q = (if p = q then 1 else 0)" for p q using plane_frameD(1)[OF F, of i] by (simp add: mat_def)
  have n1: "cnj (\<zeta> $ 1) * \<zeta> $ 1 + cnj (\<zeta> $ 2) * \<zeta> $ 2 = 1" if "norm \<zeta> = 1" for \<zeta> :: "complex ^ 2"
  proof -
    have "(cmod (\<zeta> $ 1))\<^sup>2 + (cmod (\<zeta> $ 2))\<^sup>2 = 1" using that unfolding norm_vec_def L2_set_def by (simp add: sum_2)
    hence "of_real ((cmod (\<zeta> $ 1))\<^sup>2 + (cmod (\<zeta> $ 2))\<^sup>2) = (1 :: complex)" by simp
    thus ?thesis unfolding of_real_add complex_norm_square by (simp add: mult.commute)
  qed
  have cxy: "cinner x y * cinner y x = of_real ((1 + 4 * t) / (4 + t))"
  proof -
    have "cinner x y = cnj (\<xi> $ 1) * \<eta> $ 1 * (adj (W i) ** W i) $ 1 $ 1 + cnj (\<xi> $ 1) * \<eta> $ 2 * (adj (W i) ** W i) $ 1 $ 2
        + cnj (\<xi> $ 2) * \<eta> $ 1 * (adj (W i) ** W i) $ 2 $ 1 + cnj (\<xi> $ 2) * \<eta> $ 2 * (adj (W i) ** W i) $ 2 $ 2"
      unfolding x_def y_def cinner_def matrix_vector_mult_def vec_lambda_beta sum_2 product_entry sum_4 complex_cnj_add complex_cnj_mult by algebra
    hence "cinner x y = cinner \<xi> \<eta>" unfolding I cinner_def sum_2 by simp
    thus ?thesis unfolding cinner_commute[of y x] tc[symmetric] by (simp only: complex_norm_square)
  qed
  have dd: "(cmod \<delta>)\<^sup>2 = 1 - (1 + 4 * t) / (4 + t)"
  proof -
    have "\<delta> * cnj \<delta> = (cnj (\<xi> $ 1) * \<xi> $ 1 + cnj (\<xi> $ 2) * \<xi> $ 2) * (cnj (\<eta> $ 1) * \<eta> $ 1 + cnj (\<eta> $ 2) * \<eta> $ 2) - cinner \<xi> \<eta> * cnj (cinner \<xi> \<eta>)"
      unfolding \<delta>_def cinner_def sum_2 complex_cnj_add complex_cnj_diff complex_cnj_mult complex_cnj_cnj by algebra
    hence "complex_of_real ((cmod \<delta>)\<^sup>2) = of_real (1 - (cmod (cinner \<xi> \<eta>))\<^sup>2)"
      unfolding n1[OF nx] n1[OF ny] complex_norm_square[symmetric] by simp
    thus ?thesis unfolding of_real_eq_iff tc .
  qed
  have wd: "wedge (\<chi> a b. if b = 1 then x $ a else y $ a) $ j = \<delta> * ?w $ j" for j
  proof -
    have m: "minor2 (\<chi> a b. if b = 1 then x $ a else y $ a) p q = \<delta> * minor2 (W i) p q" for p q
      unfolding minor2_def \<delta>_def x_def y_def matrix_vector_mult_def vec_lambda_beta sum_2 by (simp, algebra)
    have "\<forall>j. wedge (\<chi> a b. if b = 1 then x $ a else y $ a) $ j = \<delta> * ?w $ j" unfolding forall_6 wedge_entries m by (intro conjI) algebra+
    thus ?thesis by blast
  qed
  have wn: "(cmod (\<Sum>j\<in>UNIV. \<delta> * ?w $ j * of_real (E u $ j)))\<^sup>2 = (1 - (1 + 4 * t) / (4 + t)) / 6" for u
  proof -
    have "?f (E u) = of_real (sqrt 6) * (\<Sum>j\<in>UNIV. ?w $ j * of_real (E u $ j))"
      unfolding val_def g_def h_def inner_vec_def complex_eq_iff by (simp add: sum_distrib_left mult_ac)
    hence "(cmod (of_real (sqrt 6) * (\<Sum>j\<in>UNIV. ?w $ j * of_real (E u $ j))))\<^sup>2 = 1" using E1[of u] by simp
    hence e: "(cmod (\<Sum>j\<in>UNIV. ?w $ j * of_real (E u $ j)))\<^sup>2 = 1 / 6" unfolding norm_mult power_mult_distrib by simp
    have l: "(\<Sum>j\<in>UNIV. \<delta> * ?w $ j * of_real (E u $ j)) = \<delta> * (\<Sum>j\<in>UNIV. ?w $ j * of_real (E u $ j))"
      unfolding sum_distrib_left by (simp only: mult.assoc)
    show ?thesis unfolding l norm_mult power_mult_distrib dd e by simp
  qed
  have row: "(\<Sum>v\<in>UNIV. J u v * K u v) = 5 * \<tau>" for u
  proof -
    have "complex_of_real (\<Sum>v\<in>UNIV. J u v * K u v) = (\<Sum>v\<in>UNIV. rot_val x (E u) (E v) * rot_val y (E u) (E v))" unfolding Jc by simp
    also have "\<dots> = (\<Sum>l\<in>UNIV. rot_row x (E u) $ l * rot_row y (E u) $ l)" unfolding rot_val_def by (rule orthonormal_sum[OF E])
    also have "\<dots> = of_real (2 * ((1 + 4 * t) / (4 + t)) - 1 + 4 * ((1 - (1 + 4 * t) / (4 + t)) / 6))"
      unfolding rot_row_mixed wd wn cxy xx E by simp
    also have "2 * ((1 + 4 * t) / (4 + t)) - 1 + 4 * ((1 - (1 + 4 * t) / (4 + t)) / 6) = 5 * \<tau>"
    proof -
      have e: "(1 + 4 * t) / (4 + t) = 1 / 4 + 15 / 4 * \<tau>" unfolding t4 using t by (simp add: field_simps)
      show ?thesis unfolding e by (simp add: field_simps)
    qed
    finally show ?thesis unfolding of_real_eq_iff .
  qed
  have JK: "J u v * K u v = \<tau>" if uv: "u \<noteq> v" for u v
  proof (cases "Im (?f (E u) * cnj (?f (E v))) = 0")
    case False
    thus ?thesis using good[OF uv] by blast
  next
    case True
    have g: "J u l * K u l = \<tau>" if "l \<in> UNIV - {u, v}" for l
      by (rule good) (use that three[of u v l] uv True in auto)
    have c4: "card (UNIV - {u, v}) = 4" using uv by (simp add: card_Diff_subset)
    have "(\<Sum>l\<in>UNIV. J u l * K u l) = (\<Sum>l\<in>{u, v}. J u l * K u l) + (\<Sum>l\<in>UNIV - {u, v}. J u l * K u l)"
      by (simp add: sum.subset_diff[of "{u, v}" UNIV] add.commute)
    also have "(\<Sum>l\<in>UNIV - {u, v}. J u l * K u l) = (\<Sum>l\<in>UNIV - {u, v}. \<tau>)" by (rule sum.cong[OF refl g])
    finally show ?thesis unfolding row using uv c4 K0 by simp
  qed
  have orth: "(\<Sum>l\<in>UNIV. Re (rot_val z (E u) (E l)) * Re (rot_val z (E v) (E l))) = 0" if "u \<noteq> v" for z u v
  proof -
    have "complex_of_real (\<Sum>l\<in>UNIV. Re (rot_val z (E u) (E l)) * Re (rot_val z (E v) (E l))) = (\<Sum>l\<in>UNIV. rot_val z (E u) (E l) * rot_val z (E v) (E l))"
      unfolding of_real_sum of_real_mult rot_val_real[symmetric] ..
    also have "\<dots> = (\<Sum>l\<in>UNIV. rot_row z (E u) $ l * rot_row z (E v) $ l)" unfolding rot_val_def by (rule orthonormal_sum[OF E])
    also have "\<dots> = 0" unfolding rot_row_square E using that by simp
    finally show ?thesis by (simp only: of_real_eq_0_iff)
  qed
  have oJ: "(\<Sum>l\<in>UNIV. J u l * J v l) = 0" and oK: "(\<Sum>l\<in>UNIV. K u l * K v l) = 0" if "u \<noteq> v" for u v
    unfolding J_def K_def by (rule orth[OF that])+
  show False by (rule no_two_rotations[OF anti(1) t0 JK oJ oK K0(2)])
qed

text \<open>The same for any index type with four elements.\<close>

lemma plane_frame_reindex:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite" and \<phi> :: "'n::finite \<Rightarrow> 'd"
  assumes F: "plane_frame V" and b: "bij \<phi>"
  shows "plane_frame (\<lambda>k. \<chi> a. V k $ \<phi> a)" and "plane_data V e s n \<Longrightarrow> plane_data (\<lambda>k. \<chi> a. V k $ \<phi> a) e s n"
proof -
  let ?W = "\<lambda>k. \<chi> a. V k $ \<phi> a"
  have c: "CARD('n) = CARD('d)" using b by (rule bij_betw_same_card)
  have eq: "\<phi> a = \<phi> b \<longleftrightarrow> a = b" for a b using b unfolding bij_def inj_def by blast
  have P: "adj (?W j) ** ?W k = adj (V j) ** V k" for j k
  proof -
    have "(adj (?W j) ** ?W k) $ p $ q = (adj (V j) ** V k) $ p $ q" for p q
      unfolding product_entry vec_lambda_beta by (rule sum.reindex_bij_betw[OF b])
    thus ?thesis by (simp add: vec_eq_iff)
  qed
  have m: "minor2 (?W k) a b = minor2 (V k) (\<phi> a) (\<phi> b)" for k a b by (simp add: minor2_def)
  show "plane_frame ?W"
    unfolding plane_frame_def P m vec_lambda_beta plane_frameD[OF F] c eq by simp
  show "plane_data ?W e s n" if "plane_data V e s n" using that unfolding plane_data_def P .
qed

theorem no_short_decomposition_four:
  fixes Rs :: "(complex ^ 'd::finite ^ 'd) list" and t :: real
  assumes d: "CARD('d) = 4" and t: "t \<noteq> 0" "t < 1" "- 1 / 4 \<le> t" and R: "rank_one_kraus (depolarizing_map t) Rs"
  shows "17 \<le> length Rs"
proof (rule ccontr)
  assume "\<not> ?thesis"
  hence "length Rs \<le> CARD('d) * CARD('d)" using d by simp
  then obtain x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd" where dec: "square_decomposition t x y" using square_decomposition_of_short_list[OF R] by blast
  have tl: "- 1 \<le> t * real CARD('d)" using t(3) d by simp
  obtain V :: "'d \<times> 'd \<Rightarrow> complex ^ 2 ^ 'd" where V: "plane_family t V" using plane_family_exists[OF dec t(1,2) tl] d by auto
  obtain e s n where D: "plane_data V e s n" and T: "trace_condition t s n" using plane_data_exists[OF V d] by blast
  have "CARD(4) = CARD('d)" using d by simp
  then obtain \<phi> :: "4 \<Rightarrow> 'd" where b: "bij \<phi>" using finite_same_card_bij[OF finite finite] by blast
  have k: "CARD('d \<times> 'd) = 16" using d by simp
  have t': "- 1 \<le> 4 * t" using t(3) by simp
  note F = plane_family_frame[OF V]
  show False by (rule no_plane_family_four[OF plane_frame_reindex(1)[OF F b] plane_frame_reindex(2)[OF F b D] T k t(1,2) t'])
qed

end
