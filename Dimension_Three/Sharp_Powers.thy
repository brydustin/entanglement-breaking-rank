theory Sharp_Powers
  imports Sharp_Systems
begin

section \<open>Powers of sharp systems\<close>

lemma sharp_kernel:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes s: "splits A x" and g: "sharp A x" and p: "pure_image A x (\<phi> *s m)" and m: "cinner m m = 1" "cinner x m = 0"
    and mx: "\<And>M. M \<in> kraus_space A \<Longrightarrow> \<exists>c. M *v m = c *s x" and W: "W \<in> complement A 2" "cinner x (W *v x) \<noteq> 0"
    and M: "M \<in> kraus_space A" "M *v m = 0" and v: "cinner x v = 0"
  shows "M *v x = 0" "cinner x (M *v v) = 0"
proof -
  note ch = splitsD(1)[OF s] and xx = splitsD(2)[OF s]
  obtain l where l: "cinner l l = 1" "cinner x l = 0" "cinner m l = 0" and e: "\<And>v. v = cinner x v *s x + cinner m v *s m + cinner l v *s l"
    using third_vector[OF xx m] by blast
  have lx: "cinner l x = 0" and lm: "cinner l m = 0" and mx0: "cinner m x = 0" using l(2,3) m(2) cinner_zero_flip by blast+
  have f0: "\<phi> \<noteq> 0" using pure_imageD(2)[OF p] by auto
  define c \<nu> \<beta> where "c = cinner (\<phi> *s m) (M *v x) * \<phi>" and "\<nu> = cinner x (M *v l)" and "\<beta> = cinner l (M *v l)"
  have Mx: "M *v x = c *s m" using pure_imageD(3)[OF p M(1)] unfolding c_def by (simp only: vec.scale_scale)
  have "cinner (\<phi> *s m) (M *v l) = 0" using splitsD(3)[OF s l(2)] M(1) unfolding separated_images[OF ch p] by blast
  hence "cinner m (M *v l) = 0" using f0 by (simp add: cinner_scale_left)
  hence Ml: "M *v l = \<nu> *s x + \<beta> *s l" using e[of "M *v l"] by (simp add: \<nu>_def \<beta>_def)
  have W1: "W \<in> complement A 1" by (rule subsetD[OF complement_decreasing[OF ch] W(1)]) simp
  have k1: "trace (P ** W ** adj Q) = 0" if "P \<in> kraus_space A" "Q \<in> kraus_space A" for P Q using W1 that unfolding first_complement by blast
  let ?f = "cinner x (W *v x)" and ?h = "cinner l (W *v l)"
  have "c = 0 \<and> \<nu> = 0"
  proof (cases "?h = 0")
    case False
    have MM: "(M ** M) *v x = 0" "(M ** M) *v m = 0" "(M ** M) *v l = (\<nu> * c) *s m + (\<beta> * \<nu>) *s x + (\<beta> * \<beta>) *s l"
      by (simp_all add: matrix_vector_mul_assoc[symmetric] Mx Ml M(2) matrix_vector_linear vec.scale_scale vec.scale_right_distrib add.assoc)
    have "?h * cinner ((M ** M) *v l) ((M ** M) *v l) = 0"
      using second_complement_trace[OF W(1) M(1) M(1) M(1) M(1)] unfolding trace_coordinates[OF e] MM(1,2) by simp
    hence z: "(\<nu> * c) *s m + (\<beta> * \<nu>) *s x + (\<beta> * \<beta>) *s l = 0" using False unfolding MM(3) by (simp add: cinner_self_zero)
    have "cinner m ((\<nu> * c) *s m + (\<beta> * \<nu>) *s x + (\<beta> * \<beta>) *s l) = \<nu> * c" "cinner l ((\<nu> * c) *s m + (\<beta> * \<nu>) *s x + (\<beta> * \<beta>) *s l) = \<beta> * \<beta>"
      by (simp_all add: cinner_plus cinner_scale_right l m lx lm mx0)
    hence lc: "\<nu> * c = 0" and b: "\<beta> = 0" unfolding z by simp_all
    have "?f * (cnj c * c) + ?h * (cnj \<nu> * \<nu>) = 0"
      using k1[OF M(1) M(1)] unfolding trace_coordinates[OF e] Mx Ml M(2) b by (simp add: cinner_scale_left cinner_scale_right xx m mx0 mult.commute)
    thus ?thesis using lc W(2) False by auto
  next
    case True
    have "?f * (cnj c * c) = 0"
      using k1[OF M(1) M(1)] unfolding trace_coordinates[OF e] Mx Ml M(2) True by (simp add: cinner_plus cinner_scale_left cinner_scale_right xx m mx0 lx lm l mult.commute)
    hence c: "c = 0" using W(2) by simp
    have "\<nu> = 0"
    proof (rule ccontr)
      assume l0: "\<nu> \<noteq> 0"
      obtain C where C: "C \<in> kraus_space A" "C *v m \<noteq> 0" using no_common_kernel[OF ch, of m] m(1) by fastforce
      obtain d where d: "C *v m = d *s x" using mx[OF C(1)] by blast
      have d0: "d \<noteq> 0" using C(2) d by auto
      have sep: "cinner (M *v l) (C *v x) = 0" "cinner (C *v x) (M *v l) = 0"
        using separatedD[OF separated_sym[OF splitsD(3)[OF s l(2)]] M(1) C(1)] separatedD[OF splitsD(3)[OF s l(2)] C(1) M(1)] .
      have 1: "cinner m (W *v l) * cinner (M *v l) (C *v m) = 0" using k1[OF C(1) M(1)] unfolding trace_coordinates[OF e] Mx M(2) c True sep(1) by simp
      have 2: "cinner l (W *v m) * cinner (C *v m) (M *v l) = 0" using k1[OF M(1) C(1)] unfolding trace_coordinates[OF e] Mx M(2) c True sep(2) by simp
      have "cinner (M *v l) (C *v m) = cnj \<nu> * d" "cinner (C *v m) (M *v l) = cnj d * \<nu>"
        unfolding Ml d by (simp_all add: cinner_plus cinner_scale_left cinner_scale_right xx lx l)
      hence z: "cinner m (W *v l) = 0" "cinner l (W *v m) = 0" using 1 2 l0 d0 by simp_all
      have tr: "?f + cinner m (W *v m) = 0"
      proof -
        have "trace (mat 1 ** W ** adj (mat 1)) = 0" using complement_traceless[OF ch W(1)] by simp
        thus ?thesis unfolding trace_coordinates[OF e] by (simp add: xx m l lx lm mx0 True)
      qed
      let ?p = "x + m" and ?q = "x - m"
      have "separated A ?p ?q"
        unfolding separated_def
      proof (intro ballI)
        fix P Q assume PQ: "P \<in> kraus_space A" "Q \<in> kraus_space A"
        have o: "cinner (P *v x) (Q *v m) = 0" "cinner (Q *v x) (P *v l) = 0" "cinner (Q *v l) (P *v x) = 0" "cinner (Q *v x) (P *v m) = 0" "cinner (Q *v m) (P *v x) = 0" "cinner (P *v m) (Q *v x) = 0"
          using separatedD[OF splitsD(3)[OF s m(2)]] separatedD[OF splitsD(3)[OF s l(2)]] separatedD[OF separated_sym[OF splitsD(3)[OF s m(2)]]]
            separatedD[OF separated_sym[OF splitsD(3)[OF s l(2)]]] PQ by blast+
        have "?f * cinner (Q *v x) (P *v x) + cinner m (W *v m) * cinner (Q *v m) (P *v m) = 0"
          using k1[OF PQ] unfolding trace_coordinates[OF e] o z True by simp
        moreover have "cinner m (W *v m) = - ?f" using tr by (simp add: add_eq_0_iff2)
        ultimately have "?f * (cinner (Q *v x) (P *v x) - cinner (Q *v m) (P *v m)) = 0" by (simp add: algebra_simps)
        hence "cinner (Q *v x) (P *v x) = cinner (Q *v m) (P *v m)" using W(2) by simp
        hence "cinner (P *v x) (Q *v x) = cinner (P *v m) (Q *v m)" by (metis cinner_commute)
        thus "cinner (P *v ?p) (Q *v ?q) = 0" by (simp add: matrix_vector_linear cinner_plus cinner_diff o)
      qed
      with g consider c where "?p = c *s x" | c where "?q = c *s x" unfolding sharp_def by blast
      thus False
      proof cases
        case 1
        have "cinner m ?p = 1" by (simp add: cinner_plus mx0 m)
        thus False unfolding 1 by (simp add: cinner_scale_right mx0)
      next
        case 2
        have "cinner m ?q = -1" by (simp add: cinner_diff mx0 m)
        thus False unfolding 2 by (simp add: cinner_scale_right mx0)
      qed
    qed
    thus ?thesis using c by simp
  qed
  hence c0: "c = 0" and l0: "\<nu> = 0" by simp_all
  show "M *v x = 0" unfolding Mx c0 by simp
  have "M *v v = cinner m v *s (M *v m) + cinner l v *s (M *v l)" by (subst e[of v]) (simp add: v matrix_vector_linear)
  thus "cinner x (M *v v) = 0" unfolding Ml M(2) l0 by (simp add: cinner_scale_right l(2))
qed

theorem sharp_powers:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes s: "splits A x" and r: "rigid A x" and g: "sharp A x" and p: "pure_image A x x'" and nx: "\<And>c. x' \<noteq> c *s x"
    and ne: "\<exists>M\<in>kraus_space A. \<exists>v. cinner x v = 0 \<and> (\<forall>c. M *v v \<noteq> c *s x)"
    and d: "2 \<le> mspace.dim (complement A 3)"
  shows "complement A 3 = complement A 2"
proof (cases "mspace.dim (complement A 2) \<le> 2")
  case True thus ?thesis by (rule small_dimension_end[OF splitsD(1)[OF s] d])
next
  case big: False
  note ch = splitsD(1)[OF s] and xx = splitsD(2)[OF s] and x0 = splitsD(4)[OF s]
  obtain T where T: "T \<in> kraus_space A" "T *v x = x'" using pure_active[OF ch p] pure_imageD(3)[OF p] by (metis vec.scale_one)
  have sub: "complement A 2 \<subseteq> complement A 1" "complement A 3 \<subseteq> complement A 2" by (rule complement_decreasing[OF ch], simp)+
  obtain m where m: "cinner m m = 1" "cinner x m = 0"
    and li: "\<And>p q. cinner x p = 0 \<Longrightarrow> cinner x q = 0 \<Longrightarrow> outer x p + outer q x \<in> complement A 2 \<Longrightarrow> (\<exists>c. p = c *s m) \<and> (\<exists>c. q = c *s m)"
    using sharp_crossing_line[OF s r g p nx ne] by blast
  have mx0: "cinner m x = 0" by (rule cinner_zero_flip[OF m(2)])
  have form: "\<exists>a b. W = outer x (a *s m) + outer (b *s m) x" if W: "W \<in> complement A 2" "cinner x (W *v x) = 0" for W
  proof -
    have "W \<in> crossing x" using rigid_crossing(1)[OF s r _ W(2)] W(1) sub(1) by blast
    then obtain u v where uv: "cinner x u = 0" "cinner x v = 0" "W = outer x u + outer v x" unfolding crossing_def by blast
    thus ?thesis using li[OF uv(1,2)] W(1) by blast
  qed
  have gm: "cinner x ((outer x (a *s m) + outer (b *s m) x) *v m) = cnj a" "cinner m ((outer x (a *s m) + outer (b *s m) x) *v x) = b" for a b
    by (simp_all add: matrix_vector_linear cinner_outer cinner_plus cinner_scale_left cinner_scale_right xx m mx0)
  have both: "outer x m \<in> complement A 2" "outer m x \<in> complement A 2"
  proof -
    have "\<exists>W\<in>complement A 2. W \<noteq> 0 \<and> cinner x (W *v x) = 0 \<and> cinner x (W *v m) = 0"
    proof (rule ccontr)
      assume n: "\<not> ?thesis"
      have "mspace.dim (complement A 2) \<le> 2"
        by (rule dim_two_functionals[OF subspace_perp, where f = "\<lambda>W. cinner x (W *v x)" and g = "\<lambda>W. cinner x (W *v m)"]) (use n in \<open>auto simp: image_functional\<close>)
      thus False using big by blast
    qed
    then obtain W where W: "W \<in> complement A 2" "W \<noteq> 0" "cinner x (W *v x) = 0" "cinner x (W *v m) = 0" by blast
    obtain a b where ab: "W = outer x (a *s m) + outer (b *s m) x" using form[OF W(1,3)] by blast
    have "a = 0" using W(4) unfolding ab gm by simp
    hence Wb: "W = mscale b (outer m x)" unfolding ab by (simp add: outer_zeros outer_scales)
    hence "b \<noteq> 0" using W(2) by auto
    hence "outer m x = mscale (1 / b) W" unfolding Wb by (simp add: mspace.scale_scale)
    thus 1: "outer m x \<in> complement A 2" using mspace.subspace_scale[OF subspace_perp W(1)] by simp
    show "outer x m \<in> complement A 2" using perp_power_system_adj[OF 1] by (simp add: adj_outer)
  qed
  have mx: "\<exists>c. M *v m = c *s x" if M: "M \<in> kraus_space A" for M
  proof -
    have "T ** outer x m ** adj M \<in> complement A 1" by (rule kraus_space_image[OF _ T(1) M]) (use both(1) in \<open>simp add: numeral_2_eq_2\<close>)
    hence "separated A x' (M *v m)" unfolding sandwich_outer T(2) separated_iff .
    thus ?thesis using g nx unfolding sharp_def by blast
  qed
  obtain C0 where C0: "C0 \<in> kraus_space A" "C0 *v m \<noteq> 0" using no_common_kernel[OF ch, of m] m(1) by fastforce
  obtain c where c: "C0 *v m = c *s x" using mx[OF C0(1)] by blast
  have c0: "c \<noteq> 0" using C0(2) c by auto
  define C where "C = mscale (1 / c) C0"
  have C: "C \<in> kraus_space A" "C *v m = x" unfolding C_def using kraus_space_scale[OF C0(1)] c c0 by (simp_all add: matrix_vector_linear vec.scale_scale)
  have x'x: "cinner x' x = 0" using separatedD[OF splitsD(3)[OF s m(2)] T(1) C(1)] unfolding T(2) C(2) .
  have "\<exists>\<phi>. x' = \<phi> *s m"
  proof -
    have "\<exists>W\<in>complement A 3. W \<noteq> 0 \<and> cinner x (W *v x) = 0"
    proof (rule ccontr)
      assume n: "\<not> ?thesis"
      have "\<exists>B. complement A 3 \<subseteq> mspace.span {B}" by (rule dim_one_functional[OF subspace_perp, where f = "\<lambda>W. cinner x (W *v x)"]) (use n in \<open>auto simp: image_functional\<close>)
      then obtain B where "complement A 3 \<subseteq> mspace.span {B}" by blast
      hence "mspace.dim (complement A 3) \<le> card {B}" by (intro mspace.dim_le_card) simp_all
      thus False using d by simp
    qed
    then obtain W where W: "W \<in> complement A 3" "W \<noteq> 0" "cinner x (W *v x) = 0" by blast
    obtain a b where ab: "W = outer x (a *s m) + outer (b *s m) x" using form[OF _ W(3)] W(1) sub(2) by blast
    obtain a b where ab: "outer x (a *s m) + outer (b *s m) x \<in> complement A 3" "a \<noteq> 0"
    proof (cases "a = 0")
      case True
      hence "b \<noteq> 0" using W(2) unfolding ab by (auto simp: outer_zeros)
      moreover have "outer x (b *s m) + outer (a *s m) x \<in> complement A 3" using perp_power_system_adj[OF W(1)] unfolding ab crossing_adj .
      ultimately show ?thesis using that by blast
    qed (use that W(1) ab in blast)
    have "T ** (outer x (a *s m) + outer (b *s m) x) ** adj C \<in> complement A 2"
      by (rule kraus_space_image[OF _ T(1) C(1)]) (use ab(1) in \<open>simp add: numeral_3_eq_3 numeral_2_eq_2\<close>)
    hence Z: "outer x' (a *s x) + outer (b *s (T *v m)) (C *v x) \<in> complement A 2" unfolding crossing_sandwich matrix_vector_linear T(2) C(2) .
    obtain t where t: "T *v m = t *s x" using mx[OF T(1)] by blast
    define k where "k = cinner x' (C *v x)"
    have Cx: "C *v x = k *s x'" unfolding k_def by (rule pure_imageD(3)[OF p C(1)])
    have "outer x' (a *s x) + outer (b *s (T *v m)) (C *v x) = outer x ((cnj (b * t) * k) *s x') + outer (cnj a *s x') x"
      unfolding t Cx by (simp add: outer_def vec_eq_iff algebra_simps)
    hence "\<exists>c. cnj a *s x' = c *s m" using li[of "(cnj (b * t) * k) *s x'" "cnj a *s x'"] Z cinner_zero_flip[OF x'x] by (simp add: cinner_scale_right)
    then obtain e where "cnj a *s x' = e *s m" by blast
    hence "x' = (e / cnj a) *s m" using ab(2) by (simp add: vec_eq_iff field_simps)
    thus ?thesis by blast
  qed
  then obtain \<phi> where \<phi>: "x' = \<phi> *s m" by blast
  have "\<exists>W\<in>complement A 2. cinner x (W *v x) \<noteq> 0"
  proof (rule ccontr)
    assume n: "\<not> ?thesis"
    have "W = 0" if W: "W \<in> complement A 2" "cinner x (W *v m) = 0" "cinner m (W *v x) = 0" for W
    proof -
      obtain a b where ab: "W = outer x (a *s m) + outer (b *s m) x" using form[OF W(1)] n W(1) by blast
      have "a = 0" "b = 0" using W(2,3) unfolding ab gm by simp_all
      thus ?thesis unfolding ab by (simp add: outer_zeros)
    qed
    hence "mspace.dim (complement A 2) \<le> 2"
      by (intro dim_two_functionals[OF subspace_perp, where f = "\<lambda>W. cinner x (W *v m)" and g = "\<lambda>W. cinner m (W *v x)"]) (simp_all add: image_functional)
    thus False using big by blast
  qed
  then obtain W where W: "W \<in> complement A 2" "cinner x (W *v x) \<noteq> 0" by blast
  have ker: "cinner x (M *v v) = 0" if "M \<in> kraus_space A" "M *v m = 0" "cinner x v = 0" for M v
    by (rule sharp_kernel(2)[OF s g p[unfolded \<phi>] m mx W that])
  obtain l where l: "cinner l l = 1" "cinner x l = 0" "cinner m l = 0" using third_vector[OF xx m] by blast
  define \<mu> where "\<mu> M = cinner x (M *v m)" for M
  have Mm: "M *v m = \<mu> M *s x" if "M \<in> kraus_space A" for M
  proof -
    obtain c where "M *v m = c *s x" using mx[OF \<open>M \<in> kraus_space A\<close>] by blast
    thus ?thesis by (simp add: \<mu>_def cinner_scale_right xx)
  qed
  have ml: "cinner x (M *v l) = \<mu> M * cinner x (C *v l)" if M: "M \<in> kraus_space A" for M
  proof -
    have N: "M - mscale (\<mu> M) C \<in> kraus_space A" by (intro kraus_space_diff kraus_space_scale M C(1))
    have "(M - mscale (\<mu> M) C) *v m = 0" by (simp add: matrix_vector_linear C(2) Mm[OF M])
    from ker[OF N this l(2)] show ?thesis by (simp add: matrix_vector_linear cinner_diff cinner_scale_right)
  qed
  have "cinner x (C *v l) = 0"
  proof -
    have "(\<Sum>i\<in>UNIV. cnj (\<mu> (A i)) * \<mu> (A i)) = cinner m m" unfolding channel_columns[OF ch, of m m, symmetric]
      by (intro sum.cong refl) (simp add: Mm[OF kraus_in_space] cinner_scale_left cinner_scale_right xx)
    moreover have "(\<Sum>i\<in>UNIV. cnj (\<mu> (A i)) * \<mu> (A i)) * cinner x (C *v l) = cinner m l" unfolding channel_columns[OF ch, of m l, symmetric] sum_distrib_right
      by (intro sum.cong refl) (simp add: Mm[OF kraus_in_space] cinner_scale_left ml[OF kraus_in_space])
    ultimately show ?thesis using m(1) l(3) by simp
  qed
  hence "separated A m l" unfolding separated_def by (auto simp: Mm ml cinner_scale_left)
  with g consider c where "m = c *s x" | c where "l = c *s x" unfolding sharp_def by blast
  hence False
  proof cases
    case 1 thus False using m by (metis cinner_scale_left cinner_scale_right mult_zero_right zero_neq_one)
  next
    case 2 thus False using l(1,2) by (metis cinner_scale_left cinner_scale_right mult_zero_right zero_neq_one)
  qed
  thus ?thesis ..
qed

end
