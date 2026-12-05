# Rodada 83 · Sumner, custo de raiz e extensão após poda

O alvo geral é imergir qualquer árvore orientada de ordem $n$ em qualquer torneio de ordem $2n-2$. A [H3 interna](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3) restringe a árvore e o torneio. Nesta rodada provamos cotas para duas árvores específicas e um critério de Hall para recolocações. A classificação de reservas usa o torneio de 32 vértices da [R82](../82/README.md).

## 1. A árvore inteira da R82 em qualquer torneio de ordem 29 ou maior

A árvore tem 17 vértices e oito folhas. Na orientação dada e com raiz 12, as componentes não triviais das arestas que se aproximam da raiz são os caminhos $11\to0$, $13\to6\to5\to4$ e $16\to8$. No lema de @iskamag cada componente contribui com o número de vértices mais o número de fontes menos dois. O custo é $1+3+1=5$. A hipótese cardinal é $17+8+5=29+1$. O lema auxiliar da [H2 aceita](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H2) admite esta aplicação mesmo quando a hipótese $3\ell\le n+3$ do enunciado final da H2 falha.

`SumnerRound83.Root29.embeds29` aplica diretamente `dross_havet_embed_of_exists_gamma_le`. A formalização verifica a orientação, que o grafo é uma árvore, as distâncias efetivas a 12, o fecho transitivo reflexivo das arestas selecionadas, as oito folhas e o custo. A conclusão quantifica sobre todo torneio finito com pelo menos 29 vértices e usa o predicado oficial `Embeds`. [Aplicação](Root29.lean) · [Lema público de @iskamag](https://github.com/lefttosolve2/open-math-agents/blob/9742e1cb34d47ed200229ae0897886cbeb49fe33/proofs/SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H2.lean#L2172) · [Dross e Havet](https://doi.org/10.1016/j.jctb.2021.06.003)

Os pivôs do projeto ainda dão **26** para a mesma árvore rotulada. Num torneio com 26 vértices, o lema de graus fornece um vértice com pelo menos uma entrada e 11 saídas. Se tem pelo menos 17 saídas, usamos o rótulo 2 como pivô, com orçamentos de uma entrada e 17 saídas. Se tem de 11 a 16 saídas, dispõe de pelo menos nove entradas, e o rótulo 3 tem orçamentos de nove entradas e 11 saídas. Os certificados dos ramos preservam todas as arestas da árvore. O certificado estabelece a suficiência de 26. [Certificados dos pivôs](Sumner_TreePivots.lean) · [Teorema sobre a árvore original da R77/R82](Sumner_Family83.lean)

## 2. Primeiro caso que ultrapassa o orçamento da raiz

Seja $T_t$ a árvore obtida adicionando $t$ folhas que apontam para 0 e $t$ folhas que recebem aresta de 8. Então $n=17+2t$, $\ell=8+2t$ e o orçamento necessário para deduzir $2n-2$ pelo lema é sempre $n-\ell-1=8$. As duas colunas de custo dão o mínimo entre todas as raízes nas orientações indicada e invertida.

| $t$ | $n$ | $\ell$ | Menor custo direto | Menor custo inverso | Cota pelo lema de raiz | $2n-2$ |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 17 | 8 | 5 | 8 | 29 | 32 |
| 1 | 19 | 10 | 7 | 10 | 35 | 36 |
| 2 | 21 | 12 | 9 | 12 | 41 | 40 |

As raízes 12 e 13 realizam o mínimo direto. As raízes 9, 10, 14, 15 e as novas folhas de saída de 8 realizam o mínimo inverso. Assim, **$t=2$ é o primeiro caso**. Essa árvore satisfaz as condições da H3 sobre a árvore. Em particular, os graus forçariam 0 e 8 a pertencer a um coração conexo de quatro vértices. Sua distância é oito. Para $t=2$ provamos também que a árvore se imerge em todo torneio com pelo menos **36 vértices**. Em ordem 36 os pivôs 2 e 5 exigem respectivamente (1 entrada, 23 saídas) e (13 entradas, 15 saídas). Eles cobrem os graus de saída de 15 a 34 de um vértice com pelo menos uma entrada. [Mínimos e cotas em Lean](Sumner_Family83.lean) · [Hipóteses da árvore em H3](Sumner_Profile83.lean)

**Prova matemática para todo $t$.** Na floresta das arestas direcionadas para a raiz, cada componente não trivial tem uma aresta a menos que vértices. O número de fontes menos um é a soma, nos vértices, dos excessos $\max(d^--1,0)$ do grau de entrada da componente. Portanto o custo total é o número de arestas selecionadas mais a soma desses excessos, contando também as componentes isoladas com contribuição zero.

Fixe uma raiz antiga. Na orientação direta, de cada par novo só a aresta da nova folha para 0 é selecionada. O vértice 0 já tem uma entrada selecionada. Os vizinhos 1 e 11 apontam para 0, e no máximo um deles pode ser o vizinho na direção da raiz. Assim, cada folha acrescenta uma aresta e uma unidade de excesso. Na orientação inversa o mesmo argumento vale em 8, usando as antigas folhas 14 e 15. Uma raiz nova é trocada por uma raiz antiga de mesmo tipo por um automorfismo que permuta folhas irmãs, usando 11 ou 14. Logo os mínimos para todo $t$ são **$5+2t$ e $8+2t$**. O argumento para todo $t$ é uma prova matemática. Os três primeiros pares de mínimos, a métrica nesse intervalo e as cotas de imersão 26 e 36 foram certificados em Lean. A enumeração independente calcula o custo pela expressão original por componentes. [Verificação independente](verify_family.py)

## 3. Critério exato para a troca de duas vagas

Sejam $f,g$ duas colocações injetivas do núcleo. As vagas finais são as vagas de $f$ acrescidas das posições liberadas e privadas das posições recém-ocupadas. Suponha que os pais de todas as folhas exceto $a$ conservem suas imagens. Nas vagas finais, forme o quadro $O$ com as listas das folhas estacionárias e com a linha de $a$ vazia. Seja $A$ a lista de $a$ na nova posição de seu pai. Escreva $r$ para o posto de $O$, e $F$ para o conjunto de posições cuja remoção reduz esse posto. Então $g$ permite uma cópia com $k$ folhas exatamente quando preserva as arestas do núcleo e
$$
k\le r\quad\text{ou}\quad(k=r+1\ \text{ e }\ A\setminus F\ne\varnothing).
$$
O teorema permite duas vagas, números maiores de vagas, ciclos de permutação e reatribuição das folhas. Para testar aumento estrito toma-se $k$ igual ao posto antigo mais um. [Critério](Sumner_TwoVacancies.lean) · [Lema de uma linha reaproveitado](../82/Sumner_SingleRow.lean)

Na R82 as imagens dos rótulos 2, 3 e 4 passam a 12, 13 e 2. São liberadas 3 e 4, e ocupadas 12 e 13. O único pai de folha que muda é 2. O posto residual é sete. A folha excepcional tem a lista $\{3,4,29,30,31\}$, e há um emparelhamento das outras sete que deixa 29 livre. O critério produz oito folhas, frente às sete iniciais. A enumeração dá $F=\{3,9,10,11\}$. [Aplicação em Lean](Sumner_TwoWitness.lean) · [Posto inicial](../82/Sumner_MoveMinimum.lean)

## 4. Todas as reservas do torneio da R82

Removemos as folhas $12\to2$ e $13\to6$. A árvore podada tem 15 vértices e seis folhas, satisfaz $3\ell=n+3$ e entra em qualquer torneio de ordem 28 pela H2. Para uma reserva $S$ de quatro vértices e uma cópia no complemento, sejam $A$ e $B$ os conjuntos de predecessores em $S$ das imagens dos dois pais. A cópia se estende com destinos distintos em $S$ se e somente se $A$ e $B$ são não vazios e $|A\cup B|\ge2$.

| Classe disjunta | Reservas | Exemplo |
|---|---:|---|
| Atende a todo par de pais distintos no complemento | 1.190 | $\{0,2,3,4\}$ |
| Atende a toda cópia podada, embora falhe para algum par externo | 167 | $\{0,1,3,4\}$ |
| Admite uma cópia podada que falha | 34.603 | $\{0,1,2,3\}$ |
| Total | 35.960 | |

Assim **1.357** reservas atendem a toda cópia podada. Para as 34.603 negativas, o programa verifica individualmente uma cópia testemunha e a falha de todos os pares distintos da reserva. Para as 167 da segunda classe, outro reconhecedor verifica os pares incompatíveis decompondo a árvore em dois braços que se encontram no sumidouro 4. O primeiro reconhecedor usa busca exaustiva nas imagens dos rótulos. Em Lean, para $\{0,2,3,4\}$, provamos que **cada cópia** dos 15 vértices no complemento pode ser estendida mantendo todas as suas imagens. [Lema e reserva explícita](Sumner_Reserve.lean) · [Enumeração e verificação dos dois braços](verify_reserves.py)

## Verificação, referências e lacuna

A aplicação direta à cota 29 foi compilada em Lean 4.33.1, com quatro consultas `#print axioms`. Em Lean 4.8.0 foram recompilados seis módulos, auditados 23 resultados e revalidadas pelo kernel 623 declarações. As dependências dos teoremas auditados contêm somente `propext`, `Classical.choice` e `Quot.sound`. A auditoria não encontrou `sorryAx` nem axioma matemático introduzido pelo projeto. [Auditoria](Sumner_Audit83.lean) · [Revalidação](Sumner_Replay83.lean)

Os módulos `Sumner_*.lean` usam o Lean 4.8.0 do projeto. O arquivo `Root29.lean` usa o Lean 4.33.1 da contribuição externa, com Mathlib em `0df444a360eaa60ab8c11dca51a86af692955474` e Formal Conjectures em `9097e2f90e66`. Para reproduzir a aplicação direta com um ambiente oficial já configurado, compile a prova H2 pública como módulo `DrossHavetH2` e então `Root29.lean`. Como alternativa, o script abaixo extrai os sete lemas usados da redução R1 e os dez lemas usados da H2, com seus corpos originais, confere as assinaturas SHA-256 dos três arquivos e usa o módulo oficial de torneios. [Preparador](prepare_root_helper.py) · [Prova pública aceita, PR 4703](https://github.com/lefttosolve2/open-math-agents/pull/4703) · [Log da rodada](verification.log)

```sh
python rodadas/34/verify.py rodadas/83 --cached
python rodadas/83/verify_family.py
python rodadas/83/verify_reserves.py
```

Para a reprodução seletiva, use o ambiente Lake de Formal Conjectures no commit indicado e um diretório de saída dedicado. Na sequência abaixo, SUMNER, R1, H2 e ROUND são os caminhos dos arquivos de origem e do diretório desta rodada. Defina BUILD como diretório de saída e exporte BUILD e ROUND para o shell que executa os comandos. Deixe o módulo `FormalConjecturesForMathlib.Combinatorics.Digraph.Tournament` disponível no ambiente.

```sh
python "$ROUND/prepare_root_helper.py" --sumner "$SUMNER" --r1 "$R1" --h2 "$H2" --out "$BUILD"
lake env lean -R "$BUILD" -o "$BUILD/RootPrerequisites.olean" "$BUILD/RootPrerequisites.lean"
lake env sh -c 'export LEAN_PATH="$BUILD:$LEAN_PATH"; lean -DmaxHeartbeats=24000000 -R "$BUILD" -o "$BUILD/DrossHavetH2.olean" "$BUILD/DrossHavetH2.lean" && lean -DwarningAsError=true "$ROUND/Root29.lean"'
```

Para comparar com resultados existentes, consultamos a H2 aceita, a redução com a H3 residual, o trabalho de Dross–Havet, os lemas de graus e de Hall das rodadas anteriores, os predicados oficiais e os resultados de distância, árvores e cardinalidade da Mathlib. O método do custo de raiz vem da contribuição pública. Os certificados de instância, a cota alternativa por pivôs, o limiar da família, o critério especializado e a classificação das reservas são os resultados desta rodada.

Para o resultado geral ainda falta deduzir das hipóteses da H3 a existência de uma boa recolocação ou de uma cópia podada com dois predecessores disponíveis. Uma meta intermediária é provar, por pivôs, a cota $32+4t$ para todos os $T_t$.
