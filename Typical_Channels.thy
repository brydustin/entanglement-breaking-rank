theory Typical_Channels
  imports Almost_Every_Unitary
begin

section \<open>Typical channels\<close>

text \<open>The channels on $M_d$ with $N$ Kraus operators are the first block columns of the unitary matrices of size $Nd$.
As before, a typical unitary is the Cayley transform of $X-X^*$ for almost every matrix $X$.\<close>

definition first_column :: "'k::finite \<Rightarrow> complex ^ ('k \<times> 'd::finite) ^ ('k \<times> 'd) \<Rightarrow> 'k \<Rightarrow> complex ^ 'd ^ 'd" where
  "first_column o1 U i = (\<chi> a b. U $ (i, a) $ (o1, b))"

lemma first_column_products:
  fixes U :: "complex ^ ('k::finite \<times> 'd::finite) ^ ('k \<times> 'd)"
  shows "(\<Sum>i\<in>UNIV. adj (first_column o1 U i) ** first_column o1 U i) $ b $ c = (adj U ** U) $ (o1, b) $ (o1, c)"
  by (simp add: first_column_def matrix_matrix_mult_def adj_def sum_over_pairs)

lemma first_column_channel: "adj U ** U = mat 1 \<Longrightarrow> channel (first_column o1 U)"
proof -
  assume U: "adj U ** U = mat 1"
  have "(\<Sum>i\<in>UNIV. adj (first_column o1 U i) ** first_column o1 U i) $ b $ c = mat 1 $ b $ c" for b c
    unfolding first_column_products U by (simp add: mat_def)
  thus "channel (first_column o1 U)" unfolding channel_def vec_eq_iff by blast
qed

lemma channel_is_first_column:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes "channel A"
  shows "\<exists>U. adj U ** U = mat 1 \<and> first_column o1 U = A"
proof -
  define v :: "'k \<times> 'd \<Rightarrow> complex ^ ('k \<times> 'd)" where "v p = (\<chi> q. A (fst q) $ snd q $ snd p)" for p
  let ?J = "{p. fst p = o1} :: ('k \<times> 'd) set"
  have v: "cinner (v p) (v q) = (\<Sum>i\<in>UNIV. adj (A i) ** A i) $ snd p $ snd q" for p q
    by (simp add: cinner_def v_def sum_over_pairs matrix_matrix_mult_def adj_def)
  have "cinner (v p) (v q) = (if p = q then 1 else 0)" if "p \<in> ?J" "q \<in> ?J" for p q
    unfolding v assms[unfolded channel_def] using that by (simp add: mat_def prod_eq_iff)
  from unitary_completion[of ?J v, OF this] obtain U where U: "adj U ** U = mat 1" "\<And>p. p \<in> ?J \<Longrightarrow> U *v axis p 1 = v p" by blast
  have "U $ q $ (o1, b) = v (o1, b) $ q" for q b using arg_cong[OF U(2)[of "(o1, b)"], of "\<lambda>u. u $ q"] by (simp add: axis_entry(2))
  hence "first_column o1 U i = A i" for i by (simp add: first_column_def v_def vec_eq_iff)
  thus ?thesis using U(1) by (intro exI[of _ U]) (simp add: fun_eq_iff)
qed

subsection \<open>The channel that shifts digits\<close>

text \<open>Label the basis vectors by $0\le x<d$. The Kraus operator $A_r$ maps $e_x$ to $e_{\lfloor x/N\rfloor}$ if the last digit of
$x$ in base $N$ is $r$, and to $0$ otherwise.\<close>

lemma digit_shift_channel:
  "\<exists>(A :: 'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd) (o2 :: 'd). channel A \<and>
    (\<forall>k. CARD('d) \<le> CARD('k) ^ k \<longrightarrow> (\<forall>x. \<exists>w\<in>words k. word A w = outer (axis o2 1) (axis x 1)))"
proof -
  let ?N = "CARD('k)" and ?D = "CARD('d)"
  obtain h where h: "bij_betw h (UNIV :: 'd set) {0..<?D}" using ex_bij_betw_finite_nat[of "UNIV :: 'd set"] by auto
  obtain g where g: "bij_betw g (UNIV :: 'k set) {0..<?N}" using ex_bij_betw_finite_nat[of "UNIV :: 'k set"] by auto
  have hi: "h a = h b \<longleftrightarrow> a = b" and hl: "h a < ?D" and hs: "n < ?D \<Longrightarrow> \<exists>a. h a = n" for a b n
    using bij_betw_imp_inj_on[OF h] bij_betw_imp_surj_on[OF h] by (auto simp: inj_def set_eq_iff image_iff) metis+
  have gi: "g a = g b \<longleftrightarrow> a = b" and gs: "n < ?N \<Longrightarrow> \<exists>a. g a = n" for a b n
    using bij_betw_imp_inj_on[OF g] bij_betw_imp_surj_on[OF g] by (auto simp: inj_def set_eq_iff image_iff) metis+
  have N: "0 < ?N" by simp
  define A :: "'k \<Rightarrow> complex ^ 'd ^ 'd" where "A r = (\<chi> a x. if h a = h x div ?N \<and> h x mod ?N = g r then 1 else 0)" for r
  have one: "(\<Sum>z\<in>UNIV. f z * (if h z = n \<and> Q then 1 else 0)) = (if Q then f (inv h n) else 0)" if nD: "n < ?D" for f :: "'d \<Rightarrow> complex" and n Q
  proof -
    obtain z0 where z0: "h z0 = n" using hs[OF nD] by blast
    have "inv h n = z0" using z0 hi by (auto intro: inv_f_eq simp: inj_def)
    moreover have "h z = n \<longleftrightarrow> z = z0" for z using z0 hi by auto
    ultimately show ?thesis by (cases Q) (simp_all add: if_distrib[of "\<lambda>x. _ * x"] cong: if_cong)
  qed
  have iv: "h (inv h n) = n" if nD: "n < ?D" for n using someI_ex[OF hs[OF nD]] by (simp add: inv_def)
  have dl: "h x div ?N < ?D" for x using hl[of x] div_le_dividend[of "h x" ?N] by linarith
  have "channel A"
  proof -
    have "(\<Sum>r\<in>UNIV. adj (A r) ** A r) $ x $ y = mat 1 $ x $ y" for x y
    proof -
      have "(adj (A r) ** A r) $ x $ y = (if h y mod ?N = g r then cnj (A r $ inv h (h y div ?N) $ x) else 0)" for r
        unfolding matrix_matrix_mult_def adj_def vec_lambda_beta by (subst (2) A_def) (simp only: vec_lambda_beta one[OF dl])
      hence e: "(adj (A r) ** A r) $ x $ y = (if h y mod ?N = g r \<and> h y div ?N = h x div ?N \<and> h x mod ?N = g r then 1 else 0)" for r
        by (simp add: A_def iv[OF dl])
      obtain r0 where r0: "g r0 = h y mod ?N" using gs[of "h y mod ?N"] by auto
      have "(h y mod ?N = g r \<and> h y div ?N = h x div ?N \<and> h x mod ?N = g r) \<longleftrightarrow> (r = r0 \<and> x = y)" for r
      proof
        assume a: "h y mod ?N = g r \<and> h y div ?N = h x div ?N \<and> h x mod ?N = g r"
        hence "h y = h x" using div_mult_mod_eq[of "h y" ?N] div_mult_mod_eq[of "h x" ?N] by metis
        thus "r = r0 \<and> x = y" using a r0 hi gi by metis
      qed (use r0 in auto)
      hence "(\<Sum>r\<in>UNIV. (adj (A r) ** A r) $ x $ y) = (\<Sum>r\<in>UNIV. if r = r0 then (if x = y then 1 else 0) else 0)"
        unfolding e by (intro sum.cong refl) simp
      thus ?thesis by (simp add: mat_def)
    qed
    thus ?thesis unfolding channel_def vec_eq_iff by blast
  qed
  moreover have W: "\<forall>n<?N ^ k. \<exists>w\<in>words k. \<forall>a x. word A w $ a $ x = (if h a = h x div ?N ^ k \<and> h x mod ?N ^ k = n then 1 else 0)" for k
  proof (induction k)
    case 0 show ?case using hi by (simp add: mat_def)
  next
    case (Suc k)
    show ?case
    proof (intro allI impI)
      fix n assume n: "n < ?N ^ Suc k"
      hence "n div ?N < ?N ^ k" using less_mult_imp_div_less[of n "?N ^ k" ?N] by (simp add: mult.commute)
      then obtain w where w: "w \<in> words k" "\<And>a x. word A w $ a $ x = (if h a = h x div ?N ^ k \<and> h x mod ?N ^ k = n div ?N then 1 else 0)" using Suc by blast
      obtain r where r: "g r = n mod ?N" using gs[of "n mod ?N"] by auto
      have "word A (r # w) $ a $ x = (if h a = h x div ?N ^ Suc k \<and> h x mod ?N ^ Suc k = n then 1 else 0)" for a x
      proof -
        have "word A (r # w) $ a $ x = (\<Sum>z\<in>UNIV. word A w $ a $ z * A r $ z $ x)" by (simp add: matrix_matrix_mult_def)
        also have "\<dots> = (if h x mod ?N = g r then word A w $ a $ inv h (h x div ?N) else 0)" unfolding A_def[of r] vec_lambda_beta one[OF dl] ..
        also have "\<dots> = (if h x mod ?N = n mod ?N \<and> h a = h x div ?N div ?N ^ k \<and> h x div ?N mod ?N ^ k = n div ?N then 1 else 0)"
        proof -
          have "h (inv h (h x div ?N)) = h x div ?N" by (rule iv[OF dl])
          thus ?thesis unfolding w(2) r by simp
        qed
        also have "(h x mod ?N = n mod ?N \<and> h a = h x div ?N div ?N ^ k \<and> h x div ?N mod ?N ^ k = n div ?N) \<longleftrightarrow> (h a = h x div ?N ^ Suc k \<and> h x mod ?N ^ Suc k = n)"
        proof -
          have 1: "h x div ?N div ?N ^ k = h x div ?N ^ Suc k" by (simp add: div_mult2_eq)
          have 2: "h x mod ?N ^ Suc k = ?N * (h x div ?N mod ?N ^ k) + h x mod ?N" by (simp add: mod_mult2_eq)
          have 3: "h x mod ?N ^ Suc k = n \<longleftrightarrow> h x mod ?N = n mod ?N \<and> h x div ?N mod ?N ^ k = n div ?N"
          proof
            assume "h x mod ?N ^ Suc k = n"
            thus "h x mod ?N = n mod ?N \<and> h x div ?N mod ?N ^ k = n div ?N" unfolding 2 using N by auto
          next
            assume "h x mod ?N = n mod ?N \<and> h x div ?N mod ?N ^ k = n div ?N"
            thus "h x mod ?N ^ Suc k = n" unfolding 2 by simp
          qed
          show ?thesis unfolding 1 3 by blast
        qed
        finally show ?thesis .
      qed
      moreover have "r # w \<in> words (Suc k)" using w(1) by (simp add: words_def)
      ultimately show "\<exists>w\<in>words (Suc k). \<forall>a x. word A w $ a $ x = (if h a = h x div ?N ^ Suc k \<and> h x mod ?N ^ Suc k = n then 1 else 0)" by blast
    qed
  qed
  obtain o2 where o2: "h o2 = 0" using hs[of 0] by auto
  have "\<exists>w\<in>words k. word A w = outer (axis o2 1) (axis x 1)" if k: "?D \<le> ?N ^ k" for k x
  proof -
    have l: "h y < ?N ^ k" for y using hl[of y] k by simp
    obtain w where w: "w \<in> words k" "\<And>a y. word A w $ a $ y = (if h a = h y div ?N ^ k \<and> h y mod ?N ^ k = h x then 1 else 0)" using W[of k] l[of x] by blast
    have "word A w $ a $ y = outer (axis o2 1) (axis x 1) $ a $ y" for a y
      unfolding w(2) using l[of y] hi[of a o2] hi[of y x] o2 by (simp add: outer_def axis_def)
    thus ?thesis using w(1) by (auto simp: vec_eq_iff)
  qed
  ultimately show ?thesis by blast
qed

subsection \<open>Polynomial conditions\<close>

lemma word_scale: "w \<in> words k \<Longrightarrow> word (\<lambda>i. mscale c (A i)) w = mscale (c ^ k) (word A w)" for A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
proof (induction k arbitrary: w)
  case (Suc k)
  then obtain i v where w: "w = i # v" "v \<in> words k" by (cases w) (auto simp: words_def)
  show ?case unfolding w(1) word.simps Suc.IH[OF w(2)] mult_mscale by (simp add: vec_eq_iff mult_ac)
qed (simp add: vec_eq_iff)

lemma matrix_polynomial_word:
  fixes F :: "'a::euclidean_space \<Rightarrow> 'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes "\<And>i. matrix_polynomial (\<lambda>x. F x i)"
  shows "matrix_polynomial (\<lambda>x. word (F x) w)"
  by (induction w) (simp_all add: matrix_polynomial_intros assms)

lemma spanning_from_determinant:
  fixes F :: "'d::finite \<times> 'd \<Rightarrow> complex ^ 'd ^ 'd"
  assumes d: "det (\<chi> p q. F p $ fst q $ snd q :: complex ^ ('d \<times> 'd) ^ ('d \<times> 'd)) \<noteq> 0"
  shows "M \<in> mspace.span (range F)"
proof -
  let ?G = "\<chi> p q. F p $ fst q $ snd q :: complex ^ ('d \<times> 'd) ^ ('d \<times> 'd)"
  obtain H where H: "H ** ?G = mat 1" using d invertible_det_nz[of ?G] by (auto simp: invertible_def)
  define c where "c p = (\<Sum>r\<in>UNIV. M $ fst r $ snd r * H $ r $ p)" for p
  have "M $ a $ b = (\<Sum>p\<in>UNIV. mscale (c p) (F p)) $ a $ b" for a b
  proof -
    have "(\<Sum>p\<in>UNIV. mscale (c p) (F p)) $ a $ b = (\<Sum>p\<in>UNIV. \<Sum>r\<in>UNIV. M $ fst r $ snd r * (H $ r $ p * ?G $ p $ (a, b)))"
      by (simp add: c_def sum_distrib_left sum_distrib_right mult_ac)
    also have "\<dots> = (\<Sum>r\<in>UNIV. M $ fst r $ snd r * (H ** ?G) $ r $ (a, b))"
      unfolding matrix_matrix_mult_def vec_lambda_beta sum_distrib_left by (rule sum.swap)
    also have "\<dots> = M $ a $ b" unfolding H by (simp add: mat_def if_distrib[of "\<lambda>x. _ * x"] cong: if_cong)
    finally show ?thesis by simp
  qed
  hence "M = (\<Sum>p\<in>UNIV. mscale (c p) (F p))" unfolding vec_eq_iff by blast
  moreover have "(\<Sum>p\<in>UNIV. mscale (c p) (F p)) \<in> mspace.span (range F)" by (intro mspace.span_sum mspace.span_scale mspace.span_base rangeI)
  ultimately show ?thesis by simp
qed

lemma full_power_system_bound:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes "power_system A k = UNIV"
  shows "CARD('d) \<le> CARD('k) ^ k"
proof -
  have cw: "card (words k :: 'k list set) = CARD('k) ^ k" using card_lists_length_eq[of "UNIV :: 'k set" k] by (simp add: words_def)
  let ?G = "(\<lambda>(v, w). adj (word A v) ** word A w) ` (words k \<times> words k)"
  have "{adj (word A v) ** word A w |v w. v \<in> words k \<and> w \<in> words k} = ?G" by auto
  hence "mspace.span ?G = UNIV" using assms unfolding power_system_words by simp
  hence "mspace.dim (UNIV :: (complex ^ 'd ^ 'd) set) \<le> card ?G" using mspace.dim_le_card[of UNIV ?G] by simp
  also have "\<dots> \<le> card (words k \<times> words k :: ('k list \<times> 'k list) set)" by (rule card_image_le) simp
  finally have "CARD('d) * CARD('d) \<le> CARD('k) ^ k * CARD('k) ^ k" unfolding dim_matrices card_cartesian_product cw .
  thus ?thesis unfolding power2_eq_square[symmetric] by (rule power2_le_imp_le) simp
qed

theorem typical_channels:
  fixes o1 :: "'k::finite"
  defines "\<Phi> \<equiv> \<lambda>X :: complex ^ ('k \<times> 'd::finite) ^ ('k \<times> 'd). first_column o1 (cayley (X - adj X))"
  shows "negligible {X. \<not> (channel (\<Phi> X) \<and> (\<forall>k. power_system (\<Phi> X) k = UNIV \<longleftrightarrow> CARD('d) \<le> CARD('k) ^ k))}"
proof -
  have sk: "adj (X - adj X) = - (X - adj X)" for X :: "complex ^ ('k \<times> 'd) ^ ('k \<times> 'd)" by (simp add: adj_minus)
  have ch: "channel (\<Phi> X)" for X unfolding \<Phi>_def by (rule first_column_channel[OF unitary_cayley[OF sk]])
  define \<delta> where "\<delta> X = det (mat 1 - (X - adj X))" for X :: "complex ^ ('k \<times> 'd) ^ ('k \<times> 'd)"
  have \<delta>: "\<delta> X \<noteq> 0" for X unfolding \<delta>_def by (rule skew_invertible[OF sk])
  define V where "V X = first_column o1 ((mat 1 + (X - adj X)) ** adjugate (mat 1 - (X - adj X)))" for X :: "complex ^ ('k \<times> 'd) ^ ('k \<times> 'd)"
  have V: "V X i = mscale (\<delta> X) (\<Phi> X i)" for X i
    using \<delta>[of X] unfolding V_def \<Phi>_def first_column_def cayley_def \<delta>_def[symmetric] by (simp add: vec_eq_iff)
  have pV: "matrix_polynomial (\<lambda>X. V X i)" for i
  proof -
    have X: "matrix_polynomial (\<lambda>X :: complex ^ ('k \<times> 'd) ^ ('k \<times> 'd). X)" by (simp add: matrix_polynomial_def complex_polynomial_entry)
    have "matrix_polynomial (\<lambda>X :: complex ^ ('k \<times> 'd) ^ ('k \<times> 'd). (mat 1 + (X - adj X)) ** adjugate (mat 1 - (X - adj X)))"
      by (intro matrix_polynomial_intros matrix_polynomial_adjugate X)
    thus ?thesis unfolding V_def first_column_def matrix_polynomial_def by simp
  qed
  obtain A :: "'k \<Rightarrow> complex ^ 'd ^ 'd" and o2 :: 'd where A: "channel A" "\<And>k x. CARD('d) \<le> CARD('k) ^ k \<Longrightarrow> \<exists>w\<in>words k. word A w = outer (axis o2 1) (axis x 1)"
    using digit_shift_channel by blast
  obtain U where U: "adj U ** U = mat 1" "first_column o1 U = A" using channel_is_first_column[OF A(1)] by blast
  obtain X0 c where X0: "cnj c * c = 1" "cayley (X0 - adj X0) = mscale c U" using cayley_surjective[OF U(1)] by blast
  have \<Phi>0: "\<Phi> X0 i = mscale c (A i)" for i unfolding \<Phi>_def X0(2) U(2)[symmetric] by (simp add: first_column_def vec_eq_iff)
  have neg: "negligible {X. power_system (\<Phi> X) k \<noteq> UNIV}" if k: "CARD('d) \<le> CARD('k) ^ k" for k
  proof -
    obtain w where w: "\<And>x. w x \<in> words k" "\<And>x. word A (w x) = outer (axis o2 1) (axis x 1)" using A(2)[OF k] by metis
    define F where "F X p = adj (word (V X) (w (fst p))) ** word (V X) (w (snd p))" for X p
    define f where "f X = det (\<chi> p q. F X p $ fst q $ snd q :: complex ^ ('d \<times> 'd) ^ ('d \<times> 'd))" for X
    have "matrix_polynomial (\<lambda>X. F X p)" for p unfolding F_def by (intro matrix_polynomial_intros matrix_polynomial_word pV)
    hence "complex_polynomial f" unfolding f_def by (intro complex_polynomial_det) (simp add: matrix_polynomial_def)
    moreover have "f X0 \<noteq> 0"
    proof -
      define s where "s = \<delta> X0 * c"
      have s: "s \<noteq> 0" using \<delta>[of X0] X0(1) by (auto simp: s_def)
      have "V X0 = (\<lambda>i. mscale s (A i))" by (simp add: fun_eq_iff V \<Phi>0 s_def vec_eq_iff)
      hence "F X0 p = mscale (cnj (s ^ k) * s ^ k) (outer (axis (fst p) 1) (axis (snd p) 1))" for p
        by (simp add: F_def word_scale[OF w(1)] w(2) mult_mscale adj_outer outer_mult_outer vec_eq_iff cinner_def axis_def if_distrib[of "\<lambda>x. _ * x"] cong: if_cong)
      hence "(\<chi> p q. F X0 p $ fst q $ snd q :: complex ^ ('d \<times> 'd) ^ ('d \<times> 'd)) = mscale (cnj (s ^ k) * s ^ k) (mat 1)"
        by (auto simp: vec_eq_iff outer_def axis_def mat_def prod_eq_iff)
      moreover have "det (mscale a (mat 1) :: complex ^ ('d \<times> 'd) ^ ('d \<times> 'd)) \<noteq> 0" if "a \<noteq> 0" for a
      proof -
        have "mscale a (mat 1) ** mscale (1 / a) (mat 1) = (mat 1 :: complex ^ ('d \<times> 'd) ^ ('d \<times> 'd))" using that by (simp add: mult_mscale vec_eq_iff)
        thus ?thesis using invertible_det_nz invertible_right_inverse by blast
      qed
      ultimately show ?thesis unfolding f_def using s by simp
    qed
    ultimately have "negligible {X. f X = 0}" by (rule negligible_complex_polynomial_zeros)
    moreover have "power_system (\<Phi> X) k = UNIV" if "f X \<noteq> 0" for X
    proof -
      have VX: "V X = (\<lambda>i. mscale (\<delta> X) (\<Phi> X i))" using V by blast
      have "F X p \<in> power_system (\<Phi> X) k" for p
      proof -
        have "F X p = mscale (cnj (\<delta> X ^ k) * \<delta> X ^ k) (adj (word (\<Phi> X) (w (fst p))) ** word (\<Phi> X) (w (snd p)))"
          unfolding F_def VX word_scale[OF w(1)] mult_mscale by (simp add: vec_eq_iff mult_ac)
        also have "\<dots> \<in> power_system (\<Phi> X) k" unfolding power_system_words by (intro mspace.span_scale mspace.span_base) (use w(1) in blast)
        finally show ?thesis .
      qed
      hence "mspace.span (range (F X)) \<subseteq> power_system (\<Phi> X) k" by (intro mspace.span_minimal subspace_power_system) blast
      thus ?thesis using spanning_from_determinant[OF that[unfolded f_def]] by blast
    qed
    hence "{X. power_system (\<Phi> X) k \<noteq> UNIV} \<subseteq> {X. f X = 0}" by blast
    ultimately show ?thesis by (rule negligible_subset)
  qed
  define E where "E k = (if CARD('d) \<le> CARD('k) ^ k then {X. power_system (\<Phi> X) k \<noteq> UNIV} else {})" for k
  have "negligible (\<Union>k. E k)" by (rule negligible_Union_nat) (simp add: E_def neg)
  moreover have "{X. \<not> (channel (\<Phi> X) \<and> (\<forall>k. power_system (\<Phi> X) k = UNIV \<longleftrightarrow> CARD('d) \<le> CARD('k) ^ k))} \<subseteq> (\<Union>k. E k)"
  proof
    fix X assume "X \<in> {X. \<not> (channel (\<Phi> X) \<and> (\<forall>k. power_system (\<Phi> X) k = UNIV \<longleftrightarrow> CARD('d) \<le> CARD('k) ^ k))}"
    then obtain k where k: "power_system (\<Phi> X) k \<noteq> UNIV" "CARD('d) \<le> CARD('k) ^ k" using ch full_power_system_bound by blast
    thus "X \<in> (\<Union>k. E k)" by (auto simp: E_def)
  qed
  ultimately show ?thesis by (rule negligible_subset)
qed

end
