theory Two_Movers
  imports Small_Overlaps
begin

section \<open>The relation between two fibres\<close>

lemma (in -) spectral_tendsto:
  fixes y :: "nat \<Rightarrow> 'k \<Rightarrow> complex ^ 'd::finite"
  assumes "\<And>k. k \<in> K \<Longrightarrow> (\<lambda>n. \<beta> n k) \<longlonglongrightarrow> \<beta>' k" "\<And>k. k \<in> K \<Longrightarrow> (\<lambda>n. y n k) \<longlonglongrightarrow> Y k"
  shows "(\<lambda>n. spectral K (y n) (\<beta> n)) \<longlonglongrightarrow> spectral K Y \<beta>'"
  unfolding spectral_def
  by (intro tendsto_sum vec_tendstoI) (simp add: outer_def, intro tendsto_mult tendsto_cnj tendsto_vec_nth assms)

text \<open>Nearly diagonal matrices that map $x_{\kappa(i)}$ to $x_{\kappa(p)}$, up to a small error.\<close>

definition first_mover :: "(nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> (nat \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd) \<Rightarrow>
    ('d \<times> 'd \<Rightarrow> 'd) \<Rightarrow> ('d \<Rightarrow> 'd \<times> 'd) \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> nat \<Rightarrow> complex ^ 'd ^ 'd" where
  "first_mover t x y a \<kappa> i p n = spectral (fibre a i) (y n) (\<lambda>j. of_real (sqrt (real CARD('d) + t n)) * cinner (y n j) (x n (\<kappa> p)))"

definition second_mover :: "(nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> (nat \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd) \<Rightarrow>
    ('d \<times> 'd \<Rightarrow> 'd) \<Rightarrow> ('d \<Rightarrow> 'd \<times> 'd) \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> nat \<Rightarrow> complex ^ 'd ^ 'd" where
  "second_mover t x y a \<kappa> i p n = spectral (fibre a p) (y n) (\<lambda>l. of_real (sqrt (real CARD('d) + t n)) * cinner (x n (\<kappa> i)) (y n l))"

context
  fixes t :: "nat \<Rightarrow> real" and x y :: "nat \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd::finite" and X Y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd"
    and e :: "'d \<Rightarrow> complex ^ 'd" and a :: "'d \<times> 'd \<Rightarrow> 'd" and \<kappa> :: "'d \<Rightarrow> 'd \<times> 'd"
  assumes A: "aligned_limit t x y X Y e a \<kappa>" and d: "2 \<le> CARD('d)"
begin

lemmas D = zero_limitD[OF Z[OF A d]]
lemmas lims = D(7) x_lim[OF A d] ref_lim[OF A d]

lemma first_mover_vector: "first_mover t x y a \<kappa> i p n *v w = (\<Sum>j\<in>fibre a i. (first_phase t x y \<kappa> p j n * cinner (y n j) w) *s y n j)"
  unfolding first_mover_def spectral_vector first_phase_def[OF A d] ..
lemma second_mover_vector: "second_mover t x y a \<kappa> i p n *v w = (\<Sum>l\<in>fibre a p. (second_phase t x y \<kappa> i l n * cinner (y n l) w) *s y n l)"
  unfolding second_mover_def spectral_vector second_phase_def[OF A d] ..

lemma fibre_frame:
  assumes w: "w \<longlonglongrightarrow> w0"
  shows "half_small t (\<lambda>n. (\<Sum>m\<in>fibre a i. cinner (y n m) (w n) *s y n m) - w n)"
proof -
  let ?o = "\<lambda>n. x n (\<kappa> i)" and ?D = "\<lambda>n. complex_of_real (real CARD('d) + t n)" and ?d = "complex_of_real (real CARD('d))"
  let ?q = "\<lambda>m n. cinner (?o n) (x n m) * cinner (x n m) (?o n)" and ?v = "\<lambda>m n. cinner (y n m) (w n) *s y n m"
  let ?T = "\<lambda>n. \<Sum>m\<in>UNIV. (?q m n * cinner (y n m) (w n)) *s y n m"
  have v: "?v m \<longlonglongrightarrow> cinner (Y m) w0 *s Y m" for m by (intro tendsto_scale_vector tendsto_cinner lims w)
  have 1: "small t (\<lambda>n. (?q m n - (if a m = i then 1 else 0)) *s ?v m n)" for m
  proof (rule small_scale(1)[OF _ v])
    show "small t (\<lambda>n. ?q m n - (if a m = i then 1 else 0))"
    proof (cases "a m = i")
      case True
      have "small t (\<lambda>n. (cinner (?o n) (x n m) - 1) * cinner (x n m) (?o n) + (cinner (x n m) (?o n) - 1))"
        by (intro small_add small_mult(1)[OF _ overlap_bounded[OF A d]] fibre_overlap[OF A d]) (simp_all add: a\<kappa>[OF A d] True)
      thus ?thesis using True by (simp add: algebra_simps)
    next
      case False
      have "small t (?q m)" by (intro half_mult overlap[OF A d]) (use False a\<kappa>[OF A d] in auto)
      thus ?thesis using False by simp
    qed
  qed
  have "small t (\<lambda>n. \<Sum>m\<in>UNIV. (?q m n - (if a m = i then 1 else 0)) *s ?v m n)" by (rule small_sum) (rule 1)
  moreover have "(\<Sum>m\<in>UNIV. (?q m n - (if a m = i then 1 else 0)) *s ?v m n) = ?T n - (\<Sum>m\<in>fibre a i. ?v m n)" for n
  proof -
    have "(\<Sum>m\<in>UNIV. (if a m = i then 1 else 0) *s ?v m n) = (\<Sum>m\<in>UNIV. if m \<in> fibre a i then ?v m n else 0)"
      by (intro sum.cong refl) (simp add: fibre_def)
    hence 1: "(\<Sum>m\<in>UNIV. (if a m = i then 1 else 0) *s ?v m n) = (\<Sum>m\<in>fibre a i. ?v m n)" by (simp add: sum.If_cases)
    have 2: "?T n = (\<Sum>m\<in>UNIV. ?q m n *s ?v m n)" by (simp only: vec.scale_scale)
    show ?thesis unfolding 1[symmetric] 2 by (simp only: vec.scale_left_diff_distrib sum_subtractf)
  qed
  ultimately have S: "small t (\<lambda>n. ?T n - (\<Sum>m\<in>fibre a i. ?v m n))" by (simp only:)
  have T: "?T n - w n = of_real (t n) *s (of_real (1 / (real CARD('d) + t n)) *s ((?d * cinner (?o n) (w n)) *s ?o n - w n))" for n
  proof -
    have D0: "?D n \<noteq> 0" using dt(1)[OF A d, of n] by (simp only: of_real_eq_0_iff)
    have "?D n *s ?T n = ?d *s (w n + (of_real (t n) * cinner (?o n) (w n)) *s ?o n)"
      unfolding decomposition_vector[OF D(1)] normal_decompositionD(1)[OF D(1)] by simp
    hence "?D n *s (?T n - w n) = ?d *s (w n + (of_real (t n) * cinner (?o n) (w n)) *s ?o n) - ?D n *s w n" by (simp only: vec.scale_right_diff_distrib)
    also have "\<dots> = of_real (t n) *s ((?d * cinner (?o n) (w n)) *s ?o n - w n)"
      by (simp add: vec.scale_right_distrib vec.scale_right_diff_distrib vec.scale_left_distrib vec.scale_scale mult_ac)
    also have "\<dots> = ?D n *s (of_real (t n) *s (of_real (1 / (real CARD('d) + t n)) *s ((?d * cinner (?o n) (w n)) *s ?o n - w n)))"
      using D0 by (simp add: vec.scale_scale)
    finally show ?thesis using D0 by (simp only: vector_mul_lcancel) simp
  qed
  have "(\<lambda>n. complex_of_real (1 / (real CARD('d) + t n)) *s ((?d * cinner (?o n) (w n)) *s ?o n - w n))
      \<longlonglongrightarrow> of_real (1 / (real CARD('d) + 0)) *s ((?d * cinner (e i) w0) *s e i - w0)"
    by (intro tendsto_scale_vector tendsto_of_real tendsto_divide tendsto_add tendsto_const D tendsto_diff tendsto_mult tendsto_cinner lims w) simp
  from half_t_scale[OF D(5) this] have H: "half_small t (\<lambda>n. ?T n - w n)" unfolding T .
  have "(\<lambda>n. ?T n - (\<Sum>m\<in>fibre a i. ?v m n)) \<longlonglongrightarrow> 0" by (rule small_tendsto_zero[OF S D(5,2)])
  from half_diff[OF H small_half[OF S this]] show ?thesis by (simp add: algebra_simps)
qed

text \<open>The numbers $\mu_n=\lambda_n/t_n$ satisfy $\mu W+\bar\mu W'\to|e_p\rangle\langle e_i|$.\<close>

theorem movers_relation:
  assumes ip: "i \<noteq> p"
  shows "\<exists>\<mu>. half_small t \<mu> \<and> (\<forall>w w0. w \<longlonglongrightarrow> w0 \<longrightarrow>
    (\<lambda>n. (\<mu> n / of_real (t n)) *s (first_mover t x y a \<kappa> i p n *v w n) + cnj (\<mu> n / of_real (t n)) *s (second_mover t x y a \<kappa> i p n *v w n))
      \<longlonglongrightarrow> cinner (e i) w0 *s e p)"
proof -
  let ?L = "first_mover t x y a \<kappa> i p" and ?R = "second_mover t x y a \<kappa> i p"
  let ?g = "row_mean x a p" and ?r = "column_mean x a i" and ?w = "first_phase t x y \<kappa> p" and ?h = "second_phase t x y \<kappa> i"
  obtain \<mu> \<nu> where \<mu>: "half_small t \<mu>" and \<nu>: "half_small t \<nu>"
    and g: "\<And>j. a j = i \<Longrightarrow> small t (\<lambda>n. ?g j n - \<mu> n * ?w j n - \<nu> n)" and r: "\<And>l. a l = p \<Longrightarrow> small t (\<lambda>n. ?r l n - cnj (\<mu> n) * ?h l n + \<nu> n)"
    using overlap_form[OF A d ip] unfolding fibre_def by blast
  let ?o = "\<lambda>n. x n (\<kappa> i)" and ?q = "\<lambda>n. x n (\<kappa> p)" and ?d = "complex_of_real (real CARD('d))"
  define r0 g0 where "r0 = ?r (\<kappa> p)" and "g0 = ?g (\<kappa> i)"
  have h0: "half_small t r0" "half_small t g0" unfolding r0_def g0_def by (rule row_col_half(2)[OF A d ip a\<kappa>[OF A d]], rule row_col_half(1)[OF A d ip a\<kappa>[OF A d]])
  have main: "small t (\<lambda>n. \<mu> n *s (?L n *v w n) + cnj (\<mu> n) *s (?R n *v w n) - of_real (t n) *s (cinner (?o n) (w n) *s ?q n))" if w: "w \<longlonglongrightarrow> w0" for w w0
  proof -
    let ?v = "\<lambda>m n. cinner (y n m) (w n) *s y n m"
    let ?F = "\<lambda>i n. \<Sum>m\<in>fibre a i. ?v m n"
    define T where "T m n = cinner (?o n) (x n m) * cinner (x n m) (?q n)" for m n
    define c where "c m n = (if a m = i then \<mu> n * ?w m n + \<nu> n + r0 n else if a m = p then g0 n + cnj (\<mu> n) * ?h m n - \<nu> n else 0)" for m n
    have v: "?v m \<longlonglongrightarrow> cinner (Y m) w0 *s Y m" for m by (intro tendsto_scale_vector tendsto_cinner lims w)
    have "small t (\<lambda>n. T m n - c m n)" for m
    proof -
      consider "a m = i" | "a m = p" "a m \<noteq> i" | "a m \<noteq> i" "a m \<noteq> p" by blast
      thus ?thesis
      proof cases
        case 1
        have "small t (\<lambda>n. (cinner (?o n) (x n m) - 1) * cinner (x n m) (?q n))"
          by (rule small_mult(1)[OF fibre_overlap[OF A d] overlap_bounded[OF A d]]) (simp add: 1 a\<kappa>[OF A d])
        from small_add[OF small_add[OF this overlap_split[OF A d 1 a\<kappa>[OF A d] ip]] g[OF 1]]
        show ?thesis using 1 by (simp add: T_def c_def r0_def algebra_simps)
      next
        case 2
        have "small t (\<lambda>n. cinner (?o n) (x n m) * (cinner (x n m) (?q n) - 1))"
          by (rule small_mult(2)[OF fibre_overlap[OF A d] overlap_bounded[OF A d]]) (simp add: 2 a\<kappa>[OF A d])
        from small_add[OF small_add[OF this overlap_split[OF A d a\<kappa>[OF A d] 2(1) ip]] r[OF 2(1)]]
        show ?thesis using 2 by (simp add: T_def c_def g0_def algebra_simps)
      next
        case 3
        have "small t (T m)" unfolding T_def by (intro half_mult overlap[OF A d]) (use 3 a\<kappa>[OF A d] in auto)
        thus ?thesis using 3 by (simp add: c_def)
      qed
    qed
    hence "small t (\<lambda>n. \<Sum>m\<in>UNIV. (T m n - c m n) *s ?v m n)" by (intro small_sum small_scale(1)[OF _ v])
    moreover have "(\<Sum>m\<in>UNIV. (T m n - c m n) *s ?v m n) = (\<Sum>m\<in>UNIV. T m n *s ?v m n)
        - (\<mu> n *s (?L n *v w n) + cnj (\<mu> n) *s (?R n *v w n) + (\<nu> n + r0 n) *s ?F i n + (g0 n - \<nu> n) *s ?F p n)" for n
    proof -
      have "(\<Sum>m\<in>UNIV. c m n *s ?v m n) = (\<Sum>m\<in>UNIV. if a m = i then (\<mu> n * ?w m n + \<nu> n + r0 n) *s ?v m n else if a m = p then (g0 n + cnj (\<mu> n) * ?h m n - \<nu> n) *s ?v m n else 0)"
        by (intro sum.cong refl) (simp add: c_def)
      also have "\<dots> = (\<Sum>m\<in>fibre a i. (\<mu> n * ?w m n + \<nu> n + r0 n) *s ?v m n) + (\<Sum>m\<in>fibre a p. (g0 n + cnj (\<mu> n) * ?h m n - \<nu> n) *s ?v m n)"
        by (rule two_fibres[OF A d ip])
      also have "(\<Sum>m\<in>fibre a i. (\<mu> n * ?w m n + \<nu> n + r0 n) *s ?v m n) = \<mu> n *s (?L n *v w n) + (\<nu> n + r0 n) *s ?F i n"
        unfolding first_mover_vector vec.scale_sum_right sum.distrib[symmetric] by (intro sum.cong refl) (simp add: vec.scale_left_distrib vec.scale_scale distrib_right mult.assoc)
      also have "(\<Sum>m\<in>fibre a p. (g0 n + cnj (\<mu> n) * ?h m n - \<nu> n) *s ?v m n) = cnj (\<mu> n) *s (?R n *v w n) + (g0 n - \<nu> n) *s ?F p n"
        unfolding second_mover_vector vec.scale_sum_right sum.distrib[symmetric] by (intro sum.cong refl) (simp add: vec.scale_left_distrib vec.scale_left_diff_distrib vec.scale_scale distrib_right left_diff_distrib mult.assoc)
      finally show ?thesis unfolding vec.scale_left_diff_distrib sum_subtractf by (simp add: algebra_simps)
    qed
    ultimately have s1: "small t (\<lambda>n. (\<Sum>m\<in>UNIV. T m n *s ?v m n)
        - (\<mu> n *s (?L n *v w n) + cnj (\<mu> n) *s (?R n *v w n) + (\<nu> n + r0 n) *s ?F i n + (g0 n - \<nu> n) *s ?F p n))" by (simp only:)
    have s2: "small t (\<lambda>n. (\<nu> n + r0 n) *s (?F i n - w n) + (g0 n - \<nu> n) *s (?F p n - w n))"
      by (rule small_add[OF half_scale[OF half_add[OF \<nu> h0(1)] fibre_frame[OF w]] half_scale[OF half_diff[OF h0(2) \<nu>] fibre_frame[OF w]]])
    have s3: "small t (\<lambda>n. (cinner (?o n) (?q n) - g0 n - r0 n) *s w n)"
      unfolding g0_def r0_def by (rule small_scale(1)[OF overlap_split[OF A d a\<kappa>[OF A d] a\<kappa>[OF A d] ip] w])
    have "(\<lambda>n. \<Sum>m\<in>UNIV. T m n *s ?v m n) \<longlonglongrightarrow> (\<Sum>m\<in>UNIV. (cinner (e i) (e (a m)) * cinner (e (a m)) (e p)) *s (cinner (Y m) w0 *s Y m))"
      unfolding T_def by (intro tendsto_sum tendsto_scale_vector tendsto_mult tendsto_cinner lims v w)
    moreover have "(\<Sum>m\<in>UNIV. (cinner (e i) (e (a m)) * cinner (e (a m)) (e p)) *s (cinner (Y m) w0 *s Y m)) = 0"
      by (intro sum.neutral) (use ip in \<open>simp add: e_orth[OF A d]\<close>)
    ultimately have T0: "(\<lambda>n. \<Sum>m\<in>UNIV. T m n *s ?v m n) \<longlonglongrightarrow> 0" by simp
    have s4: "small t (\<lambda>n. of_real (t n) *s ((1 / ?d) *s (\<Sum>m\<in>UNIV. T m n *s ?v m n)))"
      using tendsto_scale_vector[OF tendsto_const[of "1 / ?d"] T0] by (intro small_t_scale) simp
    have eq: "(\<Sum>m\<in>UNIV. T m n *s ?v m n) + of_real (t n) *s ((1 / ?d) *s (\<Sum>m\<in>UNIV. T m n *s ?v m n))
        = cinner (?o n) (?q n) *s w n + of_real (t n) *s (cinner (?o n) (w n) *s ?q n)" for n
    proof -
      let ?S = "\<Sum>m\<in>UNIV. T m n *s ?v m n"
      have "of_real (real CARD('d) + t n) *s ?S = ?d *s (cinner (?o n) (?q n) *s w n + (of_real (t n) * cinner (?o n) (w n)) *s ?q n)"
        using decomposition_vector[OF D(1), of n "?o n" "?q n" "w n"] by (simp add: T_def vec.scale_scale mult_ac)
      moreover have "of_real (real CARD('d) + t n) *s ?S = ?d *s (?S + of_real (t n) *s ((1 / ?d) *s ?S))"
        by (simp add: vec.scale_right_distrib vec.scale_left_distrib vec.scale_scale)
      ultimately have "?d *s (?S + of_real (t n) *s ((1 / ?d) *s ?S)) = ?d *s (cinner (?o n) (?q n) *s w n + (of_real (t n) * cinner (?o n) (w n)) *s ?q n)" by (simp only:)
      thus ?thesis by (simp only: vector_mul_lcancel vec.scale_scale) simp
    qed
    have "small t (\<lambda>n. - ((\<Sum>m\<in>UNIV. T m n *s ?v m n) - (\<mu> n *s (?L n *v w n) + cnj (\<mu> n) *s (?R n *v w n) + (\<nu> n + r0 n) *s ?F i n + (g0 n - \<nu> n) *s ?F p n))
        - ((\<nu> n + r0 n) *s (?F i n - w n) + (g0 n - \<nu> n) *s (?F p n - w n)) + (cinner (?o n) (?q n) - g0 n - r0 n) *s w n
        - of_real (t n) *s ((1 / ?d) *s (\<Sum>m\<in>UNIV. T m n *s ?v m n)))"
      by (intro small_add small_diff small_minus s1 s2 s3 s4)
    moreover have "- (S - (M + N + (\<nu> n + r0 n) *s Fi + (g0 n - \<nu> n) *s Fp)) - ((\<nu> n + r0 n) *s (Fi - w n) + (g0 n - \<nu> n) *s (Fp - w n)) + (oq - g0 n - r0 n) *s w n - Q = M + N - P"
      if "S + Q = oq *s w n + P" for S M N Fi Fp Q P :: "complex ^ 'd" and oq n
      using that by (simp add: vec.scale_left_distrib vec.scale_left_diff_distrib vec.scale_right_diff_distrib algebra_simps)
    ultimately show ?thesis using eq by (simp only:)
  qed
  have "(\<lambda>n. (\<mu> n / of_real (t n)) *s (?L n *v w n) + cnj (\<mu> n / of_real (t n)) *s (?R n *v w n)) \<longlonglongrightarrow> cinner (e i) w0 *s e p" if w: "w \<longlonglongrightarrow> w0" for w w0
  proof -
    have "(\<lambda>n. of_real (1 / t n) *s (\<mu> n *s (?L n *v w n) + cnj (\<mu> n) *s (?R n *v w n) - of_real (t n) *s (cinner (?o n) (w n) *s ?q n)) + cinner (?o n) (w n) *s ?q n) \<longlonglongrightarrow> 0 + cinner (e i) w0 *s e p"
      by (intro tendsto_add small_quotient_vector[OF main[OF w]] tendsto_scale_vector tendsto_cinner lims w)
    moreover have "of_real (1 / t n) *s (\<mu> n *s (?L n *v w n) + cnj (\<mu> n) *s (?R n *v w n) - of_real (t n) *s (cinner (?o n) (w n) *s ?q n)) + cinner (?o n) (w n) *s ?q n
        = (\<mu> n / of_real (t n)) *s (?L n *v w n) + cnj (\<mu> n / of_real (t n)) *s (?R n *v w n)" for n
      using D(2)[of n] by (simp add: vec.scale_right_distrib vec.scale_right_diff_distrib vec.scale_scale)
    ultimately show ?thesis by (simp only: add_0_left)
  qed
  thus ?thesis using \<mu> by blast
qed

lemma half_t: "half_small t (\<lambda>n. complex_of_real (t n))"
proof -
  have "(\<lambda>n. (norm (complex_of_real (t n)))\<^sup>2 / t n) = t" using D(2) by (simp add: fun_eq_iff power2_eq_square)
  thus ?thesis using D(5) by (simp add: half_small_def)
qed

lemma root_nu: "half_small t (\<lambda>n. of_real (sqrt (real CARD('d) + t n)) * complex_of_real (nu CARD('d) (t n)) - 1)"
proof (rule half_le[OF half_t, where C = "real CARD('d)"])
  fix n
  have "sqrt (real CARD('d) + t n) * nu CARD('d) (t n) = sqrt (1 + t n * real CARD('d))"
    unfolding nu_def real_sqrt_mult[symmetric] using dt(1)[OF A d, of n] by simp
  hence "of_real (sqrt (real CARD('d) + t n)) * complex_of_real (nu CARD('d) (t n)) - 1 = complex_of_real (sqrt (1 + t n * real CARD('d)) - 1)"
    unfolding of_real_mult[symmetric] by simp
  hence "norm (of_real (sqrt (real CARD('d) + t n)) * complex_of_real (nu CARD('d) (t n)) - 1) = \<bar>sqrt (1 + t n * real CARD('d)) - 1\<bar>" by (simp only: norm_of_real)
  also have "\<dots> \<le> \<bar>t n * real CARD('d)\<bar>" by (rule sqrt_near_one[OF D(4)])
  finally show "norm (of_real (sqrt (real CARD('d) + t n)) * complex_of_real (nu CARD('d) (t n)) - 1) \<le> real CARD('d) * norm (complex_of_real (t n))"
    by (simp add: abs_mult mult.commute)
qed

lemma mover_errors:
  assumes ip: "i \<noteq> p"
  shows "half_small t (\<lambda>n. first_mover t x y a \<kappa> i p n *v x n (\<kappa> i) - x n (\<kappa> p))" "half_small t (\<lambda>n. second_mover t x y a \<kappa> i p n *v x n (\<kappa> i) - x n (\<kappa> p))"
proof -
  let ?o = "\<lambda>n. x n (\<kappa> i)" and ?q = "\<lambda>n. x n (\<kappa> p)" and ?s = "\<lambda>n. complex_of_real (sqrt (real CARD('d) + t n))" and ?\<nu> = "\<lambda>n. complex_of_real (nu CARD('d) (t n))"
  have near: "half_small t (\<lambda>n. cinner (y n j) (x n (\<kappa> r)) - ?\<nu> n)" if "a j = r" for j r
  proof -
    have "half_small t (\<lambda>n. cinner (y n j) (x n (\<kappa> r) - x n j))" by (rule half_cinner[OF fibre_distance[OF A d] D(7)]) (simp add: a\<kappa>[OF A d] that)
    thus ?thesis unfolding cinner_diff normal_decompositionD(3)[OF D(1)] .
  qed
  have fin: "half_small t (\<lambda>n. (\<Sum>j\<in>fibre a r. c j n *s y n j) - ?q n)" if c: "\<And>j. a j = r \<Longrightarrow> half_small t (\<lambda>n. c j n - cinner (y n j) (?q n))" for c r
  proof -
    have "half_small t (\<lambda>n. (\<Sum>j\<in>fibre a r. (c j n - cinner (y n j) (?q n)) *s y n j) + ((\<Sum>j\<in>fibre a r. cinner (y n j) (?q n) *s y n j) - ?q n))"
    proof (rule half_add)
      show "half_small t (\<lambda>n. \<Sum>j\<in>fibre a r. (c j n - cinner (y n j) (?q n)) *s y n j)"
        by (intro half_sum half_bounded_scale(1)[OF c D(7)]) (simp add: fibre_def)
      show "half_small t (\<lambda>n. (\<Sum>j\<in>fibre a r. cinner (y n j) (?q n) *s y n j) - ?q n)" by (rule fibre_frame[OF lims(3)])
    qed
    thus ?thesis by (simp add: vec.scale_left_diff_distrib sum_subtractf)
  qed
  show "half_small t (\<lambda>n. first_mover t x y a \<kappa> i p n *v ?o n - ?q n)"
    unfolding first_mover_def spectral_vector
  proof (rule fin)
    fix j assume j: "a j = i"
    have "half_small t (\<lambda>n. cinner (y n j) (?q n) * ((?s n * ?\<nu> n - 1) + ?s n * (cinner (y n j) (?o n) - ?\<nu> n)))"
      by (intro half_bounded_mult[OF half_add[OF root_nu half_bounded_mult[OF near[OF j] root_lim[OF A d]]] tendsto_cinner[OF lims(1) lims(3)]])
    thus "half_small t (\<lambda>n. ?s n * cinner (y n j) (?q n) * cinner (y n j) (?o n) - cinner (y n j) (?q n))" by (simp add: algebra_simps)
  qed
  show "half_small t (\<lambda>n. second_mover t x y a \<kappa> i p n *v ?o n - ?q n)"
    unfolding second_mover_def spectral_vector
  proof (rule fin)
    fix l assume l: "a l = p"
    have s0: "?s n \<noteq> 0" for n using dt(1)[OF A d, of n] by simp
    have c: "?s n * cinner (?o n) (y n l) * cinner (y n l) (?o n) = inverse (?s n)" for n
    proof -
      have "\<kappa> i \<noteq> l" using l ip a\<kappa>[OF A d, of i] by auto
      from normal_relations(3)[OF D(1,2) dt(2,1)[OF A d] this]
      have "?s n * cinner (?o n) (y n l) * cinner (y n l) (?o n) = ?s n * of_real (1 / (real CARD('d) + t n))"
        unfolding mult.assoc cinner_mult_flip by (simp only:)
      also have "\<dots> = ?s n * inverse (?s n * ?s n)" unfolding root_square[OF A d] by (simp add: inverse_eq_divide)
      finally show ?thesis using s0[of n] by (simp add: field_simps)
    qed
    have inv: "(\<lambda>n. inverse (?s n)) \<longlonglongrightarrow> inverse (of_real (sqrt CARD('d)))" by (intro tendsto_inverse root_lim[OF A d]) simp
    have "half_small t (\<lambda>n. - (inverse (?s n) * (?s n * ?\<nu> n - 1)) - (cinner (y n l) (?q n) - ?\<nu> n))"
      by (intro half_diff half_minus half_bounded_mult[OF root_nu inv] near l)
    moreover have "- (inverse (?s n) * (?s n * ?\<nu> n - 1)) - (cinner (y n l) (?q n) - ?\<nu> n) = ?s n * cinner (?o n) (y n l) * cinner (y n l) (?o n) - cinner (y n l) (?q n)" for n
      unfolding c using s0[of n] by (simp add: algebra_simps)
    ultimately show "half_small t (\<lambda>n. ?s n * cinner (?o n) (y n l) * cinner (y n l) (?o n) - cinner (y n l) (?q n))" by (simp only:)
  qed
qed

lemma movers_limit:
  shows "first_mover t x y a \<kappa> i p \<longlonglongrightarrow> mover (fibre a i) Y (e i) (e p)" "second_mover t x y a \<kappa> i p \<longlonglongrightarrow> mover (fibre a p) Y (e i) (e p)"
proof -
  let ?k = "complex_of_real (sqrt CARD('d))"
  have yx: "cinner (Y k) (e q) = of_real (1 / sqrt CARD('d))" if "k \<in> fibre a q" for k q
    using rel(3)[OF A d, of k] that by (simp add: X_eq[OF A d] fibre_def)
  have "spectral (fibre a i) Y (\<lambda>j. ?k * cinner (Y j) (e p)) = mover (fibre a i) Y (e i) (e p)"
    unfolding mover_def spectral_def by (intro sum.cong refl) (simp add: yx)
  moreover have "(\<lambda>n. first_mover t x y a \<kappa> i p n) \<longlonglongrightarrow> spectral (fibre a i) Y (\<lambda>j. ?k * cinner (Y j) (e p))"
    unfolding first_mover_def by (intro spectral_tendsto tendsto_mult root_lim[OF A d] tendsto_cinner lims)
  ultimately show "first_mover t x y a \<kappa> i p \<longlonglongrightarrow> mover (fibre a i) Y (e i) (e p)" by simp
  have "spectral (fibre a p) Y (\<lambda>l. ?k * cinner (e i) (Y l)) = mover (fibre a p) Y (e i) (e p)"
    unfolding mover_def spectral_def
  proof (intro sum.cong refl)
    fix l assume l: "l \<in> fibre a p"
    have 1: "cinner (e i) (Y l) * cinner (Y l) (e i) = of_real (1 / CARD('d))"
      unfolding cinner_mult_flip using basis(2)[OF A d, of p i] l unfolding unbiased_to_def cmod_cinner_commute[of "e i"] by simp
    have 2: "cinner (Y l) (e i) \<noteq> 0" by (rule unbiased_nonzero[OF basis(2)[OF A d] l])
    have "?k * cinner (e i) (Y l) * cinner (Y l) (e i) = of_real (sqrt CARD('d) * (1 / CARD('d)))" unfolding mult.assoc 1 of_real_mult ..
    also have "sqrt CARD('d) * (1 / CARD('d)) = 1 / sqrt CARD('d)" using sqrt_divide_self_eq[of "real CARD('d)"] by (simp add: inverse_eq_divide)
    finally have "?k * cinner (e i) (Y l) = cinner (Y l) (e p) / cinner (Y l) (e i)" unfolding yx[OF l] nonzero_eq_divide_eq[OF 2] .
    thus "mscale (?k * cinner (e i) (Y l)) (outer (Y l) (Y l)) = mscale (cinner (Y l) (e p) / cinner (Y l) (e i)) (outer (Y l) (Y l))" by (simp only:)
  qed
  moreover have "(\<lambda>n. second_mover t x y a \<kappa> i p n) \<longlonglongrightarrow> spectral (fibre a p) Y (\<lambda>l. ?k * cinner (e i) (Y l))"
    unfolding second_mover_def by (intro spectral_tendsto tendsto_mult root_lim[OF A d] tendsto_cinner lims)
  ultimately show "second_mover t x y a \<kappa> i p \<longlonglongrightarrow> mover (fibre a p) Y (e i) (e p)" by simp
qed

theorem scaled_movers:
  assumes ip: "i \<noteq> p"
  shows "\<exists>m. (\<lambda>n. m n * of_real (t n)) \<longlonglongrightarrow> 0 \<and> (\<lambda>n. m n + cnj (m n)) \<longlonglongrightarrow> 1 \<and>
    (\<forall>w. (\<lambda>n. m n *s (first_mover t x y a \<kappa> i p n *v w) + cnj (m n) *s (second_mover t x y a \<kappa> i p n *v w)) \<longlonglongrightarrow> cinner (e i) w *s e p)"
proof -
  let ?L = "first_mover t x y a \<kappa> i p" and ?R = "second_mover t x y a \<kappa> i p" and ?o = "\<lambda>n. x n (\<kappa> i)" and ?q = "\<lambda>n. x n (\<kappa> p)"
  obtain \<mu> where \<mu>: "half_small t \<mu>" and R: "\<And>w w0. w \<longlonglongrightarrow> w0 \<Longrightarrow>
      (\<lambda>n. (\<mu> n / of_real (t n)) *s (?L n *v w n) + cnj (\<mu> n / of_real (t n)) *s (?R n *v w n)) \<longlonglongrightarrow> cinner (e i) w0 *s e p"
    using movers_relation[OF ip] by blast
  define m where "m n = \<mu> n / of_real (t n)" for n
  have mt: "m n * of_real (t n) = \<mu> n" for n using D(2)[of n] by (simp add: m_def)
  have q: "(\<lambda>n. m n *s (?L n *v ?o n - ?q n) + cnj (m n) *s (?R n *v ?o n - ?q n)) \<longlonglongrightarrow> 0"
    using small_quotient_vector[OF small_add[OF half_scale[OF \<mu> mover_errors(1)[OF ip]] half_scale[OF half_cnj[OF \<mu>] mover_errors(2)[OF ip]]]]
    by (simp add: m_def vec.scale_right_distrib vec.scale_scale)
  have "(\<lambda>n. (m n *s (?L n *v ?o n) + cnj (m n) *s (?R n *v ?o n)) - (m n *s (?L n *v ?o n - ?q n) + cnj (m n) *s (?R n *v ?o n - ?q n))) \<longlonglongrightarrow> cinner (e i) (e i) *s e p - 0"
    unfolding m_def by (intro tendsto_diff R lims q[unfolded m_def])
  moreover have "(m n *s (?L n *v ?o n) + cnj (m n) *s (?R n *v ?o n)) - (m n *s (?L n *v ?o n - ?q n) + cnj (m n) *s (?R n *v ?o n - ?q n)) = (m n + cnj (m n)) *s ?q n" for n
    by (simp add: vec.scale_right_diff_distrib vec.scale_left_distrib)
  ultimately have "(\<lambda>n. (m n + cnj (m n)) *s ?q n) \<longlonglongrightarrow> e p" by (simp add: e_orth[OF A d])
  from tendsto_cinner[OF lims(3)[of p] this] have "(\<lambda>n. m n + cnj (m n)) \<longlonglongrightarrow> 1"
    unfolding cinner_scale_right normal_decompositionD(1)[OF D(1)] mult_1_right by (simp add: e_orth[OF A d])
  moreover have "(\<lambda>n. m n * of_real (t n)) \<longlonglongrightarrow> 0" unfolding mt by (rule half_tendsto_zero[OF \<mu> D(5,2)])
  moreover have "(\<lambda>n. m n *s (?L n *v w) + cnj (m n) *s (?R n *v w)) \<longlonglongrightarrow> cinner (e i) w *s e p" for w unfolding m_def by (rule R[OF tendsto_const])
  ultimately show ?thesis by blast
qed

end

end
