theory Parallel_Classes
  imports "HOL-Analysis.Analysis"
begin

section \<open>A finite set of planes with two parallel classes\<close>

text \<open>The combinatorial part of Step 2 in the proof that no two planes meet.\<close>

lemma orthogonal_complex_zero:
  assumes "Re (cnj a * x) = 0" "Re (cnj b * x) = 0" "Re (cnj a * b) = 0" "a \<noteq> 0" "b \<noteq> 0"
  shows "x = 0"
proof -
  have 1: "Re a * Re x + Im a * Im x = 0" "Re b * Re x + Im b * Im x = 0" "Re a * Re b + Im a * Im b = 0" using assms(1-3) by simp_all
  define D where "D = Re a * Im b - Im a * Re b"
  have "D\<^sup>2 = ((Re a)\<^sup>2 + (Im a)\<^sup>2) * ((Re b)\<^sup>2 + (Im b)\<^sup>2) - (Re a * Re b + Im a * Im b)\<^sup>2" unfolding D_def by algebra
  also have "\<dots> = (cmod a)\<^sup>2 * (cmod b)\<^sup>2" unfolding 1(3) cmod_power2 by simp
  finally have "D \<noteq> 0" using assms(4,5) by auto
  moreover have "D * Re x = 0" "D * Im x = 0" unfolding D_def using 1(1,2) by algebra+
  ultimately show ?thesis by (simp add: complex_eq_iff)
qed

lemma parallel_classes:
  fixes \<alpha> :: "'k \<Rightarrow> real" and \<beta> \<omega> :: "'k \<Rightarrow> complex"
  assumes A: "finite A" and a0: "\<And>l. l \<in> A \<Longrightarrow> \<alpha> l \<noteq> 0" and w: "\<And>l. l \<in> A \<Longrightarrow> cnj (\<omega> l) * \<omega> l = 2 / 3"
    and pair: "\<And>l m. l \<in> A \<Longrightarrow> m \<in> A \<Longrightarrow> l \<noteq> m \<Longrightarrow> Re (cnj (\<omega> l) * \<omega> m) = 0 \<or>
        (\<exists>\<epsilon>. \<epsilon> * \<epsilon> = 1 \<and> \<alpha> m = \<epsilon> * \<alpha> l \<and> \<beta> m = of_real \<epsilon> * \<beta> l \<and> \<omega> m = - of_real \<epsilon> * \<omega> l)"
    and S2: "(\<Sum>l\<in>A. (\<alpha> l)\<^sup>2) = 2" and Sw: "(\<Sum>l\<in>A. of_real (\<alpha> l) * \<omega> l) = 0" and Sb: "(\<Sum>l\<in>A. of_real (\<alpha> l) * \<beta> l) = 0"
  shows "(\<exists>l m. l \<noteq> m \<and> A = {l, m} \<and> (\<alpha> l)\<^sup>2 = 1 \<and> (\<alpha> m)\<^sup>2 = 1) \<or>
    (\<exists>l m. l \<in> A \<and> m \<in> A \<and> l \<noteq> m \<and> (\<alpha> l)\<^sup>2 + (\<alpha> m)\<^sup>2 = 1 \<and> of_real (\<alpha> l) * \<beta> l + of_real (\<alpha> m) * \<beta> m = 0)"
proof -
  define R where "R l m = Re (cnj (\<omega> l) * \<omega> m)" for l m
  have sym: "R l m = R m l" for l m unfolding R_def by (simp add: algebra_simps)
  have w0: "\<omega> l \<noteq> 0" if "l \<in> A" for l using w[OF that] by auto
  have par: "\<alpha> m * R l m = - 2 / 3 * \<alpha> l \<and> (\<alpha> m)\<^sup>2 = (\<alpha> l)\<^sup>2 \<and> of_real (\<alpha> m) * \<beta> m = of_real (\<alpha> l) * \<beta> l \<and> (\<exists>\<epsilon> :: real. \<epsilon> \<noteq> 0 \<and> \<omega> m = of_real \<epsilon> * \<omega> l)"
    if h: "l \<in> A" "m \<in> A" "l \<noteq> m" "R l m \<noteq> 0" for l m
  proof -
    obtain \<epsilon> where e: "\<epsilon> * \<epsilon> = 1" "\<alpha> m = \<epsilon> * \<alpha> l" "\<beta> m = of_real \<epsilon> * \<beta> l" "\<omega> m = - of_real \<epsilon> * \<omega> l"
      using pair[OF h(1-3)] h(4) unfolding R_def by blast
    have ec: "complex_of_real \<epsilon> * of_real \<epsilon> = 1" using e(1) by (metis of_real_1 of_real_mult)
    have "cnj (\<omega> l) * \<omega> m = - of_real \<epsilon> * (cnj (\<omega> l) * \<omega> l)" unfolding e(4) by (simp only: mult_ac)
    hence "R l m = - \<epsilon> * (2 / 3)" unfolding R_def w[OF h(1)] by simp
    hence 1: "\<alpha> m * R l m = - 2 / 3 * (\<epsilon> * \<epsilon>) * \<alpha> l" unfolding e(2) by simp
    have 2: "(\<alpha> m)\<^sup>2 = (\<epsilon> * \<epsilon>) * (\<alpha> l)\<^sup>2" unfolding e(2) by algebra
    have 3: "of_real (\<alpha> m) * \<beta> m = (of_real \<epsilon> * of_real \<epsilon>) * (of_real (\<alpha> l) * \<beta> l)" unfolding e(2,3) of_real_mult by algebra
    have 4: "- \<epsilon> \<noteq> 0 \<and> \<omega> m = of_real (- \<epsilon>) * \<omega> l" using e(1,4) by auto
    show ?thesis
    proof (intro conjI)
      show "\<alpha> m * R l m = - 2 / 3 * \<alpha> l" using 1 unfolding e(1) by simp
      show "(\<alpha> m)\<^sup>2 = (\<alpha> l)\<^sup>2" using 2 unfolding e(1) by simp
      show "of_real (\<alpha> m) * \<beta> m = of_real (\<alpha> l) * \<beta> l" using 3 unfolding ec by simp
      show "\<exists>\<epsilon> :: real. \<epsilon> \<noteq> 0 \<and> \<omega> m = of_real \<epsilon> * \<omega> l" using 4 by (rule exI)
    qed
  qed
  have partner: "\<exists>l'. l' \<in> A \<and> l' \<noteq> l \<and> R l l' \<noteq> 0 \<and> (\<forall>m\<in>A. m \<noteq> l \<longrightarrow> R l m \<noteq> 0 \<longrightarrow> m = l')" if l: "l \<in> A" for l
  proof -
    define P where "P = {m \<in> A - {l}. R l m \<noteq> 0}"
    have fP: "finite P" using A by (simp add: P_def)
    have "(\<Sum>m\<in>A. \<alpha> m * R l m) = Re (cnj (\<omega> l) * (\<Sum>m\<in>A. of_real (\<alpha> m) * \<omega> m))"
      unfolding R_def sum_distrib_left Re_sum by (rule sum.cong[OF refl]) (simp add: algebra_simps)
    hence "0 = \<alpha> l * R l l + (\<Sum>m\<in>A - {l}. \<alpha> m * R l m)" unfolding Sw using A l by (simp add: sum.remove)
    also have "(\<Sum>m\<in>A - {l}. \<alpha> m * R l m) = (\<Sum>m\<in>P. - 2 / 3 * \<alpha> l)"
      by (rule sum.mono_neutral_cong_right) (use A par[OF l] in \<open>auto simp: P_def\<close>)
    also have "R l l = 2 / 3" unfolding R_def w[OF l] by simp
    finally have "\<alpha> l * (1 - real (card P)) = 0" by (simp add: algebra_simps)
    hence "card P = 1" using a0[OF l] by simp
    then obtain l' where P: "P = {l'}" by (rule card_1_singletonE)
    hence "l' \<in> P" by simp
    moreover have "m = l'" if "m \<in> A" "m \<noteq> l" "R l m \<noteq> 0" for m
    proof -
      have "m \<in> P" using that by (simp add: P_def)
      thus ?thesis unfolding P by simp
    qed
    ultimately show ?thesis unfolding P_def by blast
  qed
  have "A \<noteq> {}" using S2 by auto
  then obtain l where l: "l \<in> A" by blast
  obtain l' where l': "l' \<in> A" "l' \<noteq> l" "R l l' \<noteq> 0" and ul: "\<And>m. m \<in> A \<Longrightarrow> m \<noteq> l \<Longrightarrow> R l m \<noteq> 0 \<Longrightarrow> m = l'"
    using partner[OF l] by blast
  note pl = par[OF l l'(1) l'(2)[symmetric] l'(3)]
  show ?thesis
  proof (cases "A = {l, l'}")
    case True
    have "(\<Sum>l\<in>A. (\<alpha> l)\<^sup>2) = (\<alpha> l)\<^sup>2 + (\<alpha> l')\<^sup>2" unfolding True using l'(2) by simp
    hence "(\<alpha> l)\<^sup>2 = 1" "(\<alpha> l')\<^sup>2 = 1" using S2 pl by simp_all
    thus ?thesis using True l'(2) by blast
  next
    case False
    then obtain m where m: "m \<in> A" "m \<noteq> l" "m \<noteq> l'" using l l'(1) by blast
    have lm: "R l m = 0" using ul[OF m(1,2)] m(3) by blast
    obtain m' where m': "m' \<in> A" "m' \<noteq> m" "R m m' \<noteq> 0" and um: "\<And>x. x \<in> A \<Longrightarrow> x \<noteq> m \<Longrightarrow> R m x \<noteq> 0 \<Longrightarrow> x = m'"
      using partner[OF m(1)] by blast
    note pm = par[OF m(1) m'(1) m'(2)[symmetric] m'(3)]
    have m'l: "m' \<noteq> l" using m'(3) lm sym by metis
    have m'l': "m' \<noteq> l'"
    proof
      assume "m' = l'"
      obtain \<epsilon> :: real where e: "\<epsilon> \<noteq> 0" "\<omega> l' = of_real \<epsilon> * \<omega> l" using pl by blast
      have "cnj (\<omega> m) * \<omega> l' = of_real \<epsilon> * (cnj (\<omega> m) * \<omega> l)" unfolding e(2) by (simp only: mult_ac)
      hence "R m l' = Re (of_real \<epsilon> * (cnj (\<omega> m) * \<omega> l))" unfolding R_def by (simp only:)
      hence "R m l' = \<epsilon> * R m l" by (simp add: R_def algebra_simps)
      thus False using m'(3) lm unfolding \<open>m' = l'\<close> sym[of m l] by simp
    qed
    have "A = {l, l', m, m'}"
    proof (rule ccontr)
      assume "A \<noteq> {l, l', m, m'}"
      then obtain x where x: "x \<in> A" "x \<noteq> l" "x \<noteq> l'" "x \<noteq> m" "x \<noteq> m'" using l l'(1) m(1) m'(1) by blast
      have "\<omega> x = 0"
        by (rule orthogonal_complex_zero[of "\<omega> l" _ "\<omega> m"]) (use ul[of x] um[of x] x lm w0[OF l] w0[OF m(1)] in \<open>auto simp: R_def\<close>)
      thus False using w0[OF x(1)] by blast
    qed
    hence S: "(\<Sum>x\<in>A. f x) = f l + f l' + (f m + f m')" for f :: "'k \<Rightarrow> 'z::comm_monoid_add"
      using l'(2) m(2,3) m'(2) m'l m'l' by (simp add: add.assoc)
    have "(\<alpha> l)\<^sup>2 + (\<alpha> m)\<^sup>2 = 1" using S2 pl pm unfolding S by simp
    moreover have "of_real (\<alpha> l) * \<beta> l + of_real (\<alpha> m) * \<beta> m = 0"
    proof -
      have "of_real (\<alpha> l) * \<beta> l + of_real (\<alpha> l) * \<beta> l + (of_real (\<alpha> m) * \<beta> m + of_real (\<alpha> m) * \<beta> m) = 0"
        using Sb pl pm unfolding S by simp
      hence "2 * (of_real (\<alpha> l) * \<beta> l + of_real (\<alpha> m) * \<beta> m) = 0" by (simp add: algebra_simps)
      thus ?thesis unfolding mult_eq_0_iff by simp
    qed
    ultimately show ?thesis using l m by blast
  qed
qed

end
