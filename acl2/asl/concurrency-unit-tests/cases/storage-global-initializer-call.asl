var seed: integer = 7;

readonly func copy_seed() => integer
begin
    return seed;
end;

var initial: integer = copy_seed();

func main() => integer
begin
    let result = initial;
    return result;
end;
