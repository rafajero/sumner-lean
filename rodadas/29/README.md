# Rodada 29 · Três ramos em torneios de ordem n + 17

A conjectura de Sumner pergunta se todo torneio de ordem $2n-2$ contém toda árvore orientada de ordem $n\ge2$. Nesta rodada provamos em Lean que, para a família de três ramos da rodada 28, bastam **$n+17$** vértices, mesmo se alongarmos seis segmentos independentemente. No problema separado de fixar uma ponta do par de ramos, **16 marcas** permitem fixar as duas pontas simultaneamente. [Problema no Left to Solve](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) · [Rodada anterior](../28/README.md)

| Etapa | Meta | Resultado formalizado |
|---|---|---|
| 1 | As 64 variantes de ordem 33 em torneios de ordem 57 | Ordem 50 para todas. Há também uma prova independente em ordem 52 que recebe diretamente os tipos Lean da rodada 28. |
| 2 | Seis comprimentos arbitrários e cota $n+24$ | Ordem $n+17$ para quaisquer seis comprimentos. Com uma subdivisão em qualquer dos seis segmentos, a árvore tem 34 vértices e cabe em 51. |
| 3 | Uma ponta escolhida do par de ordem 23 em 27 marcas de um torneio de ordem 55 | As duas pontas da mesma cópia caem em quaisquer 16 marcas em todo torneio de ordem pelo menos 46. Isso permite ligar o terceiro ramo à ponta previamente escolhida. |

## Qual árvore foi provada

Cada ramo tem as setas $p\to g, y\to g, g\to u_1, u_1\to u_2, u_2\to t, p\to c, a\to c, b\to c, c\to z$ e uma aresta entre $x$ e $u_2$, cuja direção é livre. Acrescentamos $s$ vértices ao caminho de $u_1$ a $u_2$ e $r$ ao de $u_2$ à ponta. O código realiza o segundo alongamento acrescentando os vértices após $t$ e tomando o último como nova ponta. As três escolhas da direção da folha e os seis comprimentos são independentes. Ligamos as pontas de A e B e depois a de C à ponta escolhida de A ou de B. As duas setas de ligação têm direções independentes. Com comprimentos zero, são $2^6=64$ variantes rotuladas.

As árvores orientadas originais aparecem em `Tree.original`. Cada junção nessa descrição acrescenta exatamente uma seta entre duas peças disjuntas. `Tree.order` confere o número de vértices. `View.family` dá uma interpretação injetiva que preserva a raiz e cada seta da descrição original na construção auxiliar. `labelled_bound` traduz as escolhas de direção e de ponta para a convenção A, B, C da rodada 28. [Família e parâmetros](Sumner_DownForest.lean) · [Certificado e teoremas finais](Sumner_ThreeArmCertificate.lean)

## Por que bastam 17 vértices adicionais

Invertemos as setas e escolhemos como raiz uma ponta que é fonte nessa orientação. A árvore original tem 15 folhas. Na fórmula do lema 15 de Dross e Havet, cada um dos três caminhos locais acrescenta 2 à correção. Cada folha invertida acrescenta 1, e há mais 1 se a ponta central envia as duas setas de ligação na orientação original. Assim a correção é no máximo 10, e a fórmula publicada dá $n+15-1+10=n+24$. O Lean verifica a fórmula da correção para os seis comprimentos simbólicos. [Dross e Havet, teorema 12 e lema 15](https://arxiv.org/html/1812.05167v1) · [Cálculo formal](Sumner_DownForest.lean)

A contagem exata na árvore auxiliar melhora essa cota. Na construção gulosa de Dross e Havet, quando um pai recebe posições para os filhos, podemos permutá-los nessas posições seguindo um caminho hamiltoniano do torneio que elas induzem. Assim conseguimos, na mesma cópia, todas as setas do pai para os filhos e uma seta entre cada par consecutivo de filhos na ordem especificada. Formalizamos em Lean a escolha das posições, a contagem por intervalos da ordem mediana e essa permutação. A árvore auxiliar da nossa família usa os mesmos $n$ vértices e tem exatamente **18 vértices sem filhos**. O limite é portanto $n+18-1$. As subdivisões aumentam o número de vértices e preservam esses 18 terminais. A demonstração compilada usa essa construção diretamente. [Lema geral de imersão](Sumner_OrderedTrees.lean) · [Aplicação aos três ramos](Sumner_AllThreeLengths.lean)

## O resultado com marcas

No par marcado, o ramo de 12 vértices tem uma subdivisão antes ou depois da bifurcação e a folha na orientação de entrada. O ramo de 11 aceita as duas orientações da folha. A direção da ponte e a escolha da ponta que receberá o terceiro ramo são livres. Em cada um de dois blocos com pelo menos 23 vértices e oito das marcas, encontramos uma ponta marcada que pode receber qualquer um dos dois ramos. As cópias alternativas dentro de um mesmo bloco podem se sobrepor. Para a cópia final, a seta entre as duas pontas determina qual ramo usar em cada bloco. A disjunção dos blocos garante a injetividade da união. [Garantia conjunta para os ramos curtos](Sumner_JointTip.lean) · [Garantia com 16 marcas e corolário com 27](Sumner_MixedLengths.lean)

## Verificação e continuação

Usamos Lean 4.8.0 e Mathlib v4.8.0. A rechecagem recompila os dez módulos com avisos como erros, audita 42 declarações com `#print axioms`, repassa as dependências de projeto pelo núcleo e verifica exemplos concretos construídos por uma implementação independente. O núcleo recebe todas as declarações matemáticas em um ambiente limpo. A auditoria também confere que nenhuma delas depende das funções auxiliares geradas pelo compilador para execução. As únicas dependências axiomáticas nos relatórios são `propext`, `Classical.choice` e `Quot.sound`. [Auditoria](Sumner_Audit29.lean) · [Rechecagem pelo núcleo](Sumner_Replay29.lean) · [Resultados da execução](verification.log)

A partir da raiz do repositório com o ambiente da rodada 09 preparado

```sh
cd rodadas/09
lake env bash ../29/recheck.sh
```

A busca de anterioridade consultou a rodada 28 e suas dependências, a Mathlib, o mural e as reduções do Left to Solve, Dross e Havet, Ai e Lian e Benford e Montgomery. Este último trabalho dá $n+13$ para árvores com até 15 folhas quando $n$ é suficientemente grande. Aqui os limites explícitos começam em $n=33$. A construção gulosa tem origem na literatura. A contribuição para o projeto é sua formalização, a contagem de 18 terminais nesta família e o lema de marcas. A prioridade bibliográfica das cotas específicas permanece indeterminada. [Benford e Montgomery](https://arxiv.org/abs/2103.06229) · [Ai e Lian](https://arxiv.org/abs/2608.11667)

**Próxima questão.** Dar um critério geral, verificável em Lean, para transformar uma árvore orientada cujas componentes de arestas voltadas para a raiz são caminhos em uma árvore auxiliar sobre os mesmos vértices. Nesta rodada, o certificado dessa transformação é específico dos três ramos. Componentes com bifurcações internas continuam sendo uma dificuldade para alcançar árvores arbitrárias.
