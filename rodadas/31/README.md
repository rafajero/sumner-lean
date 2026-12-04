# Rodada 31 · Estrelas duplas desbalanceadas e múltiplas bifurcações

O alvo de Sumner é imergir cada árvore orientada de ordem $n\ge2$ em todo torneio de ordem $2n-2$. Formalizamos dois resultados parciais com imersões injetivas que preservam as setas originais. [Enunciado oficial](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) · [Rodada 30](../30/README.md)

## 1. Estrelas duplas

Na árvore de ordem $n=a+b+2$, o centro $x$ envia uma seta ao centro $y$ e a $a$ folhas. Outras $b$ folhas enviam setas a $y$. Seja $u(a,b)$ a menor ordem de torneio que garante a cópia.

| Hipótese | Resultado em Lean |
|---|---|
| $a,b\ge0$ | $2\max(a,b)+2\le u(a,b)\le 2n-2$ |
| $a,b\ge1$ | $u(a,b)\le 2n-4$ |
| $\min(a,b)=1$ | $u(a,b)=2\max(a,b)+2=2n-4$ |
| $(a,b)=(2,3)$ ou $(3,2)$ | $8\le u(a,b)\le10$. A cota de Sumner é 12. |

Assim, **$2n-4$ é a melhor cota uniforme da família com folhas dos dois lados em cada ordem $n\ge4$**. O torneio regular com $2\max(a,b)+1$ vértices exclui o centro de maior grau. A otimalidade de 10 para o par $2+3$ permanece indeterminada por esta prova. [Prova por graus](Sumner_UnequalStars.lean) · [Imersão rotulada e cotas exatas](Sumner_UnequalLabels.lean) · [Obstrução da rodada 16](../16/Sumner_FanSharp.lean)

Suponha $a\le b$ por inversão. Se $y$ tem pelo menos $a+b+1$ predecessores, escolhemos $x$ e suas folhas entre eles e reservamos $b$ dos restantes. Caso contrário, em ordem $2(a+b)$ há um $y$ com exatamente $a+b$ predecessores. Uma seta do conjunto dos predecessores para o dos sucessores libera uma folha externa para $x$. Na ausência dessa seta, todos os sucessores dominam todos os predecessores e podemos escolher novos centros nos lados opostos.

## 2. Várias bifurcações com raiz fonte

Para cada componente $C$ das arestas de filho para pai, conte seus $q_C$ vértices sem filhos dentro da componente. Sejam $b=\sum_C(q_C-1)$ e $s$ o número de vértices que enviam uma seta a pelo menos um filho.

**Sempre que $s\ge2b+1$, a árvore admite uma imersão em todo torneio de ordem pelo menos $2n-2$.** O Lean constrói $q_C-1$ posições extras por componente. O total $b$ é mínimo entre as alocações que reservam separadamente a cada componente os lugares exigidos pelo lema de imersão. A comparação é exata para o orçamento dessa construção. Se $d_x$ filhos apontam para $x$, também provamos $b=\sum_x\max(d_x-1,0)$, calculável na lista de arestas. [Construção e minimalidade](Sumner_MultipleForks.lean) · [Critério por graus](Sumner_ForkDegrees.lean)

O exemplo de **13 vértices** tem bifurcações binárias em 3 e 4 dentro da mesma componente. Para a raiz 0, o Lean verificou $b=2$, $s=5$ e a imersão em **todo torneio de ordem pelo menos 24**. Em Python, testamos as 13 raízes e a inversão de todas as setas. Entre as dez escolhas com raiz fonte, os critérios anteriores aprovam zero. O novo critério aprova exatamente uma, a raiz 0 na orientação original. [As doze setas e a prova](Sumner_ForkExample.lean) · [Teste de todas as raízes](check_examples.py)

## Referências e verificação

Consultamos o repositório até a rodada 30, a combinatória da Mathlib v4.8.0 e o mural e as reduções do Left to Solve. Reid e Wormald já obtiveram $2n-2$ para lagartas de diâmetro até quatro. A reserva de $q_C-1$ posições é de Dross e Havet, lema 15. A prioridade bibliográfica de $2n-4$ para as estrelas duplas de tamanhos arbitrários permanece indeterminada. [Reid e Wormald](https://research.monash.edu/en/publications/embedding-oriented-n-trees-in-tournaments/) · [Resultado sobre lagartas](https://www.cs.rhul.ac.uk/home/gutin/paperstsp/t1.pdf) · [Dross e Havet](https://arxiv.org/pdf/1812.05167)

Conferimos as 77 dependências anteriores com o commit de partida. Para recompilar os 82 módulos do projeto, auditar as 31 declarações, repassar as provas pelo núcleo e verificar os exemplos, use o ambiente Lean 4.8.0 da rodada 09. A opção `--all-project` inclui as dependências das rodadas anteriores. [Commit de partida](https://github.com/rafajero/sumner-lean/commit/caca637cf991428d891214c53427ccc584ee7da9) · [Auditoria](Sumner_Audit31.lean) · [Saída da verificação](verification.log)

```sh
cd rodadas/09
lake env python3 ../31/recheck.py --all-project
```

A conjectura geral continua aberta. O próximo passo é formalizar o compartilhamento de posições entre componentes de mesmo pai e testar quando ele recupera a cota de Sumner. [Ai e Lian, proposição 14](https://arxiv.org/html/2608.11667v1#S5)
