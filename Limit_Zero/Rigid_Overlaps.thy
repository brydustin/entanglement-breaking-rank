theory Rigid_Overlaps
  imports Limits_In_Two_Bases
begin

section \<open>The overlaps are rigid at every scale\<close>

lemma positive_multiple: "r > 0 \<Longrightarrow> z\<^sup>2 = of_real r * u \<Longrightarrow> z\<^sup>2 * of_real (cmod u) = of_real ((cmod z)\<^sup>2) * u" for z u :: complex
proof -
  assume r: "r > 0" and z: "z\<^sup>2 = of_real r * u"
  have "(cmod z)\<^sup>2 = r * cmod u" using arg_cong[OF z, of cmod] r by (simp add: norm_mult norm_power)
  thus ?thesis unfolding z by simp
qed

lemma normal_norm_one: "normal_decomposition t x y \<Longrightarrow> norm (x k) = 1" "normal_decomposition t x y \<Longrightarrow> norm (y k) = 1"
proof -
  have *: "norm v = 1" if "cinner v v = 1" for v :: "complex ^ 'd::finite"
  proof -
    have "(norm v)\<^sup>2 = 1" using that unfolding cinner_self_norm by (simp only: of_real_eq_1_iff)
    thus ?thesis using norm_ge_zero[of v] by (auto simp: power2_eq_1_iff)
  qed
  show "normal_decomposition t x y \<Longrightarrow> norm (x k) = 1" "normal_decomposition t x y \<Longrightarrow> norm (y k) = 1"
    using * normal_decompositionD(1,2) by blast+
qed

text \<open>A common phase makes all limits of the $x_{ij}$ equal to $e_i$.\<close>

lemma straighten:
  fixes e f :: "'d::finite \<Rightarrow> complex ^ 'd"
  assumes P: "product_limit t x y e f \<phi> \<theta>"
  defines "X \<equiv> \<lambda>n (i, j). cnj (\<phi> i j) *s x n (i, j)" and "Y \<equiv> \<lambda>n (i, j). cnj (\<phi> i j) *s y n (i, j)"
  shows "product_limit t X Y e f (\<lambda>_ _. 1) (\<lambda>i j. cnj (\<phi> i j) * \<theta> i j)" "cmod (cinner (X n (i, j)) (X n (p, l))) = cmod (cinner (x n (i, j)) (x n (p, l)))"
proof -
  note D = product_limitD[OF P]
  have "normal_decomposition (t n) (X n) (Y n)" for n
  proof -
    have "X n = (\<lambda>k. cnj (\<phi> (fst k) (snd k)) *s x n k)" "Y n = (\<lambda>k. cnj (\<phi> (fst k) (snd k)) *s y n k)" unfolding X_def Y_def by auto
    thus ?thesis using normal_decomposition_phases[OF D(1)[of n], of "\<lambda>k. cnj (\<phi> (fst k) (snd k))"] D(8) by simp
  qed
  moreover have "(\<lambda>n. X n (i, j)) \<longlonglongrightarrow> 1 *s e i" for i j
    using tendsto_scale_vector[OF tendsto_const[of "cnj (\<phi> i j)"] D(10)[of i j]] unit_phase(1)[OF D(8)[of i j]] unfolding X_def by (simp add: vec.scale_scale)
  moreover have "(\<lambda>n. Y n (i, j)) \<longlonglongrightarrow> (cnj (\<phi> i j) * \<theta> i j) *s f j" for i j
    using tendsto_scale_vector[OF tendsto_const[of "cnj (\<phi> i j)"] D(11)[of i j]] unfolding Y_def by (simp add: vec.scale_scale)
  ultimately show "product_limit t X Y e f (\<lambda>_ _. 1) (\<lambda>i j. cnj (\<phi> i j) * \<theta> i j)"
    unfolding product_limit_def using D(2-9) by (simp add: norm_mult)
  show "cmod (cinner (X n (i, j)) (X n (p, l))) = cmod (cinner (x n (i, j)) (x n (p, l)))"
    unfolding X_def by (simp add: cinner_scale_left cinner_scale_right norm_mult D(8))
qed

lemma equal_second_index:
  fixes e f :: "'d::finite \<Rightarrow> complex ^ 'd"
  assumes P: "product_limit t X Y e f (\<lambda>_ _. 1) \<psi>" and d: "2 \<le> CARD('d)" and ip: "i \<noteq> p" and s: "(\<lambda>n. \<bar>tau CARD('d) (t n)\<bar> / s n) \<longlonglongrightarrow> 0" "\<And>n. 0 < s n"
  shows "(\<lambda>n. cinner (X n (i, j)) (X n (p, j)) / of_real (s n)) \<longlonglongrightarrow> 0"
proof -
  note D = product_limitD[OF P]
  let ?T = "\<lambda>n. tau CARD('d) (t n)" and ?b = "\<lambda>n. cinner (Y n (p, j)) (Y n (i, j))"
  have ab: "cinner (X n (i, j)) (X n (p, j)) * ?b n = of_real (?T n)" for n using normal_decompositionD(4)[OF D(1)[of n]] ip by simp
  have b0: "?b n \<noteq> 0" for n using ab[of n] tau_nonzero[OF P d, of n] by auto
  have "?b \<longlonglongrightarrow> cinner (\<psi> p j *s f j) (\<psi> i j *s f j)" by (rule tendsto_cinner[OF D(11) D(11)])
  hence bl: "?b \<longlonglongrightarrow> cnj (\<psi> p j) * \<psi> i j" by (simp add: cinner_scale_left cinner_scale_right D(7) mult.commute)
  have nz: "cnj (\<psi> p j) * \<psi> i j \<noteq> 0" using D(9)[of p j] D(9)[of i j] by auto
  have Ts: "(\<lambda>n. complex_of_real (?T n / s n)) \<longlonglongrightarrow> 0"
  proof -
    have "\<bar>?T n / s n\<bar> = \<bar>?T n\<bar> / s n" for n unfolding abs_divide abs_of_pos[OF s(2)[of n]] ..
    hence "(\<lambda>n. \<bar>?T n / s n\<bar>) \<longlonglongrightarrow> 0" using s(1) by (simp only:)
    hence "(\<lambda>n. ?T n / s n) \<longlonglongrightarrow> 0" by (rule tendsto_rabs_zero_cancel)
    from tendsto_of_real[OF this, where 'a = complex] show ?thesis by simp
  qed
  have "(\<lambda>n. complex_of_real (?T n / s n) / ?b n) \<longlonglongrightarrow> 0 / (cnj (\<psi> p j) * \<psi> i j)" by (rule tendsto_divide[OF Ts bl nz])
  moreover have "complex_of_real (?T n / s n) / ?b n = cinner (X n (i, j)) (X n (p, j)) / of_real (s n)" for n
    unfolding of_real_divide ab[symmetric] using b0[of n] by simp
  ultimately show ?thesis by simp
qed

lemma limit_direction:
  fixes e f :: "'d::finite \<Rightarrow> complex ^ 'd"
  assumes P: "product_limit t X Y e f (\<lambda>_ _. 1) \<psi>" and d: "2 \<le> CARD('d)" and s: "\<And>n. 0 < s n" and jl: "j \<noteq> l"
    and a: "(\<lambda>n. cinner (X n (i, j)) (X n (p, l)) / of_real (s n)) \<longlonglongrightarrow> \<alpha>"
  shows "\<alpha> * (phase_column \<psi> i p j * phase_column \<psi> i p l) = cnj \<alpha>"
proof -
  note D = product_limitD[OF P]
  let ?k = "complex_of_real (1 / sqrt CARD('d))" and ?a = "\<lambda>n. cinner (X n (i, j)) (X n (p, l))" and ?C = "\<lambda>n. cinner (X n (i, j)) (Y n (p, l)) * cinner (Y n (i, j)) (X n (p, l))"
  have g: "cinner (e i) (f j) = ?k * cnj (\<psi> i j)" for i j using product_limit_overlaps[OF P, of i j] by simp
  have "(\<lambda>n. cinner (X n (i, j)) (Y n (p, l))) \<longlonglongrightarrow> cinner (1 *s e i) (\<psi> p l *s f l)" "(\<lambda>n. cinner (Y n (i, j)) (X n (p, l))) \<longlonglongrightarrow> cinner (\<psi> i j *s f j) (1 *s e p)"
    by (rule tendsto_cinner[OF D(10,11)], rule tendsto_cinner[OF D(11,10)])
  from tendsto_mult[OF this] have "?C \<longlonglongrightarrow> \<psi> p l * (?k * cnj (\<psi> i l)) * (cnj (\<psi> i j) * (?k * \<psi> p j))"
    by (simp add: cinner_scale_left cinner_scale_right cinner_commute[of "f _" "e _"] g)
  hence C: "?C \<longlonglongrightarrow> ?k * ?k * (\<psi> p l * cnj (\<psi> i l) * (cnj (\<psi> i j) * \<psi> p j))" (is "_ \<longlonglongrightarrow> ?k * ?k * ?q") by (simp only: mult_ac)
  have eq: "(?a n / of_real (s n))\<^sup>2 * of_real (cmod (?C n)) = of_real ((cmod (?a n / of_real (s n)))\<^sup>2) * ?C n" for n
  proof -
    have "\<exists>r > 0. (?a n)\<^sup>2 = of_real r * ?C n" by (rule equiangular_tight_frame(4)[OF D(1-4) d]) (use jl in simp)
    then obtain r where r: "r > 0" "(?a n)\<^sup>2 = of_real r * ?C n" by blast
    have "r / (s n)\<^sup>2 > 0" using r(1) s[of n] by simp
    moreover have "(?a n / of_real (s n))\<^sup>2 = of_real (r / (s n)\<^sup>2) * ?C n" unfolding power_divide r(2) by simp
    ultimately show ?thesis by (rule positive_multiple)
  qed
  have l1: "(\<lambda>n. (?a n / of_real (s n))\<^sup>2 * of_real (cmod (?C n))) \<longlonglongrightarrow> \<alpha>\<^sup>2 * of_real (cmod (?k * ?k * ?q))" by (intro tendsto_intros a C)
  have l2: "(\<lambda>n. (?a n / of_real (s n))\<^sup>2 * of_real (cmod (?C n))) \<longlonglongrightarrow> of_real ((cmod \<alpha>)\<^sup>2) * (?k * ?k * ?q)" unfolding eq by (intro tendsto_intros a C)
  have kk: "complex_of_real (cmod (?k * ?k * ?q)) = ?k * ?k"
  proof -
    have "cmod (?k * ?k * ?q) = 1 / sqrt CARD('d) * (1 / sqrt CARD('d))" by (simp add: norm_mult D(9) norm_divide)
    thus ?thesis by (simp only: of_real_mult)
  qed
  have k0: "?k * ?k \<noteq> 0" by simp
  have "\<alpha>\<^sup>2 * (?k * ?k) = of_real ((cmod \<alpha>)\<^sup>2) * (?k * ?k * ?q)" using LIMSEQ_unique[OF l1 l2] unfolding kk .
  hence "(?k * ?k) * \<alpha>\<^sup>2 = (?k * ?k) * (of_real ((cmod \<alpha>)\<^sup>2) * ?q)" by (simp only: mult_ac)
  hence sq: "\<alpha>\<^sup>2 = of_real ((cmod \<alpha>)\<^sup>2) * ?q" using k0 by (metis mult_left_cancel)
  have qw: "?q * (phase_column \<psi> i p j * phase_column \<psi> i p l) = 1"
  proof -
    have "?q * (phase_column \<psi> i p j * phase_column \<psi> i p l) = (cnj (\<psi> p l) * \<psi> p l) * (cnj (\<psi> i l) * \<psi> i l) * ((cnj (\<psi> i j) * \<psi> i j) * (cnj (\<psi> p j) * \<psi> p j))"
      unfolding phase_column_def by (simp only: mult_ac)
    thus ?thesis unfolding unit_phase(1)[OF D(9)] by simp
  qed
  have "\<alpha> * (\<alpha> * (phase_column \<psi> i p j * phase_column \<psi> i p l)) = of_real ((cmod \<alpha>)\<^sup>2) * (?q * (phase_column \<psi> i p j * phase_column \<psi> i p l))"
    unfolding mult.assoc[symmetric] power2_eq_square[symmetric] sq ..
  also have "\<dots> = \<alpha> * cnj \<alpha>" unfolding qw using complex_norm_square[of \<alpha>] by simp
  finally show ?thesis by (cases "\<alpha> = 0") simp_all
qed

lemma limit_cocycle:
  fixes e f :: "'d::finite \<Rightarrow> complex ^ 'd"
  assumes P: "product_limit t X Y e f (\<lambda>_ _. 1) \<psi>" and d: "2 \<le> CARD('d)" and ip: "i \<noteq> p" and s: "(\<lambda>n. \<bar>tau CARD('d) (t n)\<bar> / s n) \<longlonglongrightarrow> 0" "\<And>n. 0 < s n"
    and cross: "\<And>q j k l. q \<noteq> i \<Longrightarrow> q \<noteq> p \<Longrightarrow> j \<noteq> k \<Longrightarrow> k \<noteq> l \<Longrightarrow> (\<lambda>n. cmod (cinner (X n (i, j)) (X n (q, k))) * cmod (cinner (X n (q, k)) (X n (p, l))) / s n) \<longlonglongrightarrow> 0"
    and a: "\<And>j l. (\<lambda>n. cinner (X n (i, j)) (X n (p, l)) / of_real (s n)) \<longlonglongrightarrow> \<alpha> j l"
  shows "\<alpha> j l = \<alpha> j k + \<alpha> k l"
proof -
  note D = product_limitD[OF P]
  have X: "(\<lambda>n. X n (i, j)) \<longlonglongrightarrow> e i" for i j using D(10)[of i j] by simp
  define c where "c q = (if q = i then \<alpha> k l else 0) + (if q = p then \<alpha> j k else 0)" for q
  have "(\<lambda>n. cinner (X n (i, j)) (X n (q, k)) * cinner (X n (q, k)) (X n (p, l)) / of_real (s n)) \<longlonglongrightarrow> c q" for q
  proof -
    consider "q = i" | "q = p" | "q \<noteq> i" "q \<noteq> p" by blast
    thus ?thesis
    proof cases
      case 1
      have "(\<lambda>n. cinner (X n (i, j)) (X n (i, k)) * (cinner (X n (i, k)) (X n (p, l)) / of_real (s n))) \<longlonglongrightarrow> cinner (e i) (e i) * \<alpha> k l"
        by (intro tendsto_mult a tendsto_cinner X)
      thus ?thesis using 1 ip by (simp add: c_def D(6))
    next
      case 2
      have "(\<lambda>n. (cinner (X n (i, j)) (X n (p, k)) / of_real (s n)) * cinner (X n (p, k)) (X n (p, l))) \<longlonglongrightarrow> \<alpha> j k * cinner (e p) (e p)"
        by (intro tendsto_mult a tendsto_cinner X)
      thus ?thesis using 2 ip by (simp add: c_def D(6))
    next
      case 3
      consider "j = k" | "k = l" | "j \<noteq> k" "k \<noteq> l" by blast
      thus ?thesis
      proof cases
        case 1
        have "(\<lambda>n. (cinner (X n (i, k)) (X n (q, k)) / of_real (s n)) * cinner (X n (q, k)) (X n (p, l))) \<longlonglongrightarrow> 0 * cinner (e q) (e p)"
          by (intro tendsto_mult equal_second_index[OF P d 3(1)[symmetric] s] tendsto_cinner X)
        thus ?thesis using 1 3 by (simp add: c_def)
      next
        case 2
        have "(\<lambda>n. cinner (X n (i, j)) (X n (q, k)) * (cinner (X n (q, k)) (X n (p, k)) / of_real (s n))) \<longlonglongrightarrow> cinner (e i) (e q) * 0"
          by (intro tendsto_mult equal_second_index[OF P d 3(2) s] tendsto_cinner X)
        thus ?thesis using 2 3 by (simp add: c_def)
      next
        case jkl: 3
        have "cmod (cinner (X n (i, j)) (X n (q, k))) * cmod (cinner (X n (q, k)) (X n (p, l))) / s n
            = cmod (cinner (X n (i, j)) (X n (q, k)) * cinner (X n (q, k)) (X n (p, l)) / of_real (s n))" for n
          using s(2)[of n] by (simp add: norm_mult norm_divide)
        hence "(\<lambda>n. cmod (cinner (X n (i, j)) (X n (q, k)) * cinner (X n (q, k)) (X n (p, l)) / of_real (s n))) \<longlonglongrightarrow> 0" using cross[OF 3 jkl] by simp
        from tendsto_norm_zero_cancel[OF this] show ?thesis using 3 by (simp add: c_def)
      qed
    qed
  qed
  hence "(\<lambda>n. \<Sum>q\<in>UNIV. cinner (X n (i, j)) (X n (q, k)) * cinner (X n (q, k)) (X n (p, l)) / of_real (s n)) \<longlonglongrightarrow> (\<Sum>q\<in>UNIV. c q)" by (intro tendsto_sum)
  moreover have "(\<Sum>q\<in>UNIV. c q) = \<alpha> k l + \<alpha> j k" unfolding c_def by (simp add: sum.distrib)
  ultimately have sl: "(\<lambda>n. \<Sum>q\<in>UNIV. cinner (X n (i, j)) (X n (q, k)) * cinner (X n (q, k)) (X n (p, l)) / of_real (s n)) \<longlonglongrightarrow> \<alpha> k l + \<alpha> j k" by simp
  have "(\<lambda>n. cinner (X n (i, j)) (X n (p, l)) / of_real (s n) - (\<Sum>q\<in>UNIV. cinner (X n (i, j)) (X n (q, k)) * cinner (X n (q, k)) (X n (p, l)) / of_real (s n)))
      \<longlonglongrightarrow> \<alpha> j l - (\<alpha> k l + \<alpha> j k)" by (rule tendsto_diff[OF a sl])
  moreover
  have "(\<lambda>n. (cinner (X n (i, j)) (X n (p, l)) - (\<Sum>q\<in>UNIV. cinner (X n (i, j)) (X n (q, k)) * cinner (X n (q, k)) (X n (p, l)))) / of_real (s n)) \<longlonglongrightarrow> 0"
  proof (rule nearly_orthonormal_expansion[where x = "\<lambda>n q. X n (q, k)" and e = e and s = s])
    show "(\<lambda>n. cinner (X n (q, k)) (X n (q', k)) / of_real (s n)) \<longlonglongrightarrow> 0" if "q \<noteq> q'" for q q' by (rule equal_second_index[OF P d that s])
  qed (simp_all add: normal_decompositionD(1)[OF D(1)] X D(6) s(2) normal_norm_one(1)[OF D(1)])
  hence "(\<lambda>n. cinner (X n (i, j)) (X n (p, l)) / of_real (s n) - (\<Sum>q\<in>UNIV. cinner (X n (i, j)) (X n (q, k)) * cinner (X n (q, k)) (X n (p, l)) / of_real (s n))) \<longlonglongrightarrow> 0"
    unfolding diff_divide_distrib sum_divide_distrib .
  ultimately have "\<alpha> j l - (\<alpha> k l + \<alpha> j k) = 0" by (rule LIMSEQ_unique)
  thus ?thesis by (simp add: algebra_simps)
qed

theorem rigid_overlaps:
  fixes e f :: "'d::finite \<Rightarrow> complex ^ 'd"
  assumes P: "product_limit t x y e f \<phi> \<theta>" and d: "2 \<le> CARD('d)"
  shows "rigid_family (\<lambda>n i p j l. cmod (cinner (x n (i, j)) (x n (p, l)))) (\<lambda>n. \<bar>tau CARD('d) (t n)\<bar>) (minor_of_overlaps e f)"
  unfolding rigid_family_def
proof (intro allI impI)
  fix r s and i p :: 'd and L
  assume r: "strict_mono r" and ip: "i \<noteq> p" and s: "\<forall>n. 0 < s n" and b: "\<forall>n j l. j \<noteq> l \<longrightarrow> cmod (cinner (x (r n) (i, j)) (x (r n) (p, l))) \<le> s n"
    and T: "(\<lambda>n. \<bar>tau CARD('d) (t (r n))\<bar> / s n) \<longlonglongrightarrow> 0"
    and cross: "\<forall>q j k l. q \<noteq> i \<longrightarrow> q \<noteq> p \<longrightarrow> j \<noteq> k \<longrightarrow> k \<noteq> l \<longrightarrow> (\<lambda>n. cmod (cinner (x (r n) (i, j)) (x (r n) (q, k))) * cmod (cinner (x (r n) (q, k)) (x (r n) (p, l))) / s n) \<longlonglongrightarrow> 0"
    and L: "\<forall>j l. j \<noteq> l \<longrightarrow> (\<lambda>n. cmod (cinner (x (r n) (i, j)) (x (r n) (p, l))) / s n) \<longlonglongrightarrow> L j l"
  define \<psi> where "\<psi> i j = cnj (\<phi> i j) * \<theta> i j" for i j
  obtain X Y where XY: "product_limit t X Y e f (\<lambda>_ _. 1) \<psi>" and m: "\<And>n i j p l. cmod (cinner (X n (i, j)) (X n (p, l))) = cmod (cinner (x n (i, j)) (x n (p, l)))"
    using straighten[OF P] unfolding \<psi>_def by blast
  define F where "F n jl = (if fst jl = snd jl then 0 else cinner (X (r n) (i, fst jl)) (X (r n) (p, snd jl)) / of_real (s n))" for n and jl :: "'d \<times> 'd"
  have "norm (F n jl) \<le> 1" for n jl
    using b[rule_format, of "fst jl" "snd jl" n] s[rule_format, of n] unfolding F_def by (simp add: norm_divide m)
  from convergent_subsequences[of F 1 F, OF this this] obtain r' G where r': "strict_mono r'" and G: "\<And>jl. (\<lambda>n. F (r' n) jl) \<longlonglongrightarrow> G jl" by blast
  define \<alpha> where "\<alpha> j l = G (j, l)" for j l
  have R: "strict_mono (\<lambda>n. r (r' n))" using r r' by (simp add: strict_mono_def)
  note Q = product_limit_subsequence[OF XY R]
  note s' = s[rule_format, of "r' _"] and T' = subsequence_limit[OF T r']
  have eqz: "\<alpha> j j = 0" for j using G[of "(j, j)"] by (simp add: F_def \<alpha>_def LIMSEQ_const_iff)
  have al: "(\<lambda>n. cinner (X (r (r' n)) (i, j)) (X (r (r' n)) (p, l)) / of_real (s (r' n))) \<longlonglongrightarrow> \<alpha> j l" for j l
  proof (cases "j = l")
    case True show ?thesis unfolding True eqz by (rule equal_second_index[OF Q d ip T' s'])
  next
    case False thus ?thesis using G[of "(j, l)"] by (simp add: F_def \<alpha>_def)
  qed
  have cross': "(\<lambda>n. cmod (cinner (X (r (r' n)) (i, j)) (X (r (r' n)) (q, k))) * cmod (cinner (X (r (r' n)) (q, k)) (X (r (r' n)) (p, l))) / s (r' n)) \<longlonglongrightarrow> 0"
    if "q \<noteq> i" "q \<noteq> p" "j \<noteq> k" "k \<noteq> l" for q j k l
    unfolding m by (rule subsequence_limit[OF cross[rule_format, OF that] r'])
  have coc: "\<alpha> j l = \<alpha> j k + \<alpha> k l" for j k l by (rule limit_cocycle[OF Q d ip T' s' cross' al])
  have u: "cmod (\<psi> i j) = 1" for i j by (rule product_limitD(9)[OF XY])
  note F = phase_column_facts[of e f \<psi>, OF _ u product_limitD(6,7)[OF XY]]
  have g: "cinner (e i) (f j) = of_real (1 / sqrt CARD('d)) * cnj (\<psi> i j)" for i j using product_limit_overlaps[OF XY, of i j] by simp
  have dir: "\<alpha> j l * (phase_column \<psi> i p j * phase_column \<psi> i p l) = cnj (\<alpha> j l)" for j l
    by (cases "j = l") (simp add: eqz, rule limit_direction[OF Q d s' _ al])
  obtain a b where ab: "phase_column \<psi> i p a \<noteq> phase_column \<psi> i p b" using not_constant[OF F(1)[OF g] F(2)[OF g ip]] by metis
  obtain \<rho> where \<rho>: "\<And>j l. cmod (\<alpha> j l) = \<bar>\<rho>\<bar> * cmod (phase_column \<psi> i p j - phase_column \<psi> i p l)"
    using cocycle_rigidity[of \<alpha> "phase_column \<psi> i p", OF coc F(1)[OF g] dir ab] by blast
  have "L j l = \<bar>\<rho>\<bar> * minor_of_overlaps e f i p j l" if jl: "j \<noteq> l" for j l
  proof -
    have "(\<lambda>n. cmod (cinner (X (r (r' n)) (i, j)) (X (r (r' n)) (p, l)) / of_real (s (r' n)))) \<longlonglongrightarrow> cmod (\<alpha> j l)" by (rule tendsto_norm[OF al])
    moreover have "cmod (cinner (X (r (r' n)) (i, j)) (X (r (r' n)) (p, l)) / of_real (s (r' n))) = cmod (cinner (x (r (r' n)) (i, j)) (x (r (r' n)) (p, l))) / s (r' n)" for n
      using s'[of n] by (simp add: norm_divide m)
    ultimately have "(\<lambda>n. cmod (cinner (x (r (r' n)) (i, j)) (x (r (r' n)) (p, l))) / s (r' n)) \<longlonglongrightarrow> cmod (\<alpha> j l)" by simp
    from LIMSEQ_unique[OF subsequence_limit[OF L[rule_format, OF jl] r'] this] show ?thesis unfolding \<rho> F(3)[OF g] .
  qed
  thus "\<exists>\<rho>\<ge>0. \<forall>j l. j \<noteq> l \<longrightarrow> L j l = \<rho> * minor_of_overlaps e f i p j l" by (intro exI[of _ "\<bar>\<rho>\<bar>"]) simp
qed

text \<open>Part (b): for $d\ge4$ the limits cannot all lie in two orthonormal bases.\<close>

theorem no_product_limit:
  fixes e f :: "'d::finite \<Rightarrow> complex ^ 'd"
  assumes d: "4 \<le> CARD('d)"
  shows "\<not> product_limit t x y e f \<phi> \<theta>"
proof
  assume P: "product_limit t x y e f \<phi> \<theta>"
  have d2: "2 \<le> CARD('d)" using d by simp
  note D = product_limitD[OF P]
  let ?a = "\<lambda>n i p j l. cmod (cinner (x n (i, j)) (x n (p, l)))" and ?b = "\<lambda>n i p j l. cmod (cinner (y n (i, j)) (y n (p, l)))"
  have ab: "?a n i p j l * ?b n i p j l = \<bar>tau CARD('d) (t n)\<bar>" if "i \<noteq> p" "j \<noteq> l" for n i p j l
  proof -
    have "cmod (cinner (x n (i, j)) (x n (p, l)) * cinner (y n (p, l)) (y n (i, j))) = \<bar>tau CARD('d) (t n)\<bar>"
      by (subst normal_decompositionD(4)[OF D(1)]) (use that in simp_all)
    thus ?thesis unfolding norm_mult cmod_cinner_commute[of "y n (p, l)"] .
  qed
  have pos: "0 < ?a n i p j l \<and> 0 < ?b n i p j l" if "i \<noteq> p" "j \<noteq> l" for n i p j l
  proof -
    have "?a n i p j l * ?b n i p j l \<noteq> 0" unfolding ab[OF that] using tau_nonzero[OF P d2, of n] by simp
    thus ?thesis by auto
  qed
  have al: "(\<lambda>n. ?a n i p j l) \<longlonglongrightarrow> 0" if "i \<noteq> p" for i p j l
    using tendsto_norm[OF tendsto_cinner[OF D(10)[of i j] D(10)[of p l]]] that by (simp add: cinner_scale_left cinner_scale_right D(6))
  have bl: "(\<lambda>n. ?b n i p j l) \<longlonglongrightarrow> 0" if "j \<noteq> l" for i p j l
    using tendsto_norm[OF tendsto_cinner[OF D(11)[of i j] D(11)[of p l]]] that by (simp add: cinner_scale_left cinner_scale_right D(7))
  have rb: "rigid_family (\<lambda>n j l i p. ?b n i p j l) (\<lambda>n. \<bar>tau CARD('d) (t n)\<bar>) (\<lambda>j l i p. minor_of_overlaps e f i p j l)"
    using rigid_overlaps[OF product_limit_swap[OF P] d2] unfolding minor_swap[of f e] by simp
  show False
    by (rule no_rigid_product[where a = ?a and b = ?b, OF d distance_table_of_limit[OF P] _ _ rigid_overlaps[OF P d2] _ _ rb])
      (use pos al bl ab in blast)+
qed

end
