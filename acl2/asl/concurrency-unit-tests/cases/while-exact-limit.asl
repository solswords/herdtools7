func probe(x: integer) => boolean
begin
    let seen = x;
    return seen < 2;
end;

func main() => integer
begin
    let limit_value = 2;
    var count: integer = 0;
    while probe(count) looplimit limit_value do
        count = count + 1;
    end;
    return count;
end;
